# Seese's conjecture in Lean

[Seese.lean](Seese.lean) contains the combined theorem `Seese.paper_results`. Its conclusion, `Seese.PaperResults`, lists the statements Lean checks. Both the combined theorem and the earlier `Seese.main_results` take their literature inputs as explicit hypotheses.

## Results in the manuscript

| Result | Lean entry point |
| --- | --- |
| Theorem 1, all finite graphs by a single MSO transduction | [theorem1_from_literature](Seese/Theorem1.lean) |
| Corollary 2, decidability implies bounded cliquewidth | [finite_corollary_from_literature](Seese/FiniteCorollary.lean) |
| Theorem 3, exactly the finite outputs and the decidability consequence | [exactlyFinite_from_literature and bounded_from_literature](Seese/Countable.lean) |
| Theorem 13, simultaneous descriptions in an activation order | [activation_from_dmt](Seese/Theorem13.lean) |
| Corollary 23, a decidable tree class and two transductions recovering each input | [trees_from_literature](Seese/TreeCoding.lean) |
| Corollary 24, agreement of MSO and CMSO and the strict hierarchy | [Hierarchy.hierarchy_from_literature](Seese/Hierarchy.lean) |
| Corollary 25, monadic MSO dependence and the binary witness | [corollary25_from_literature](Seese/DependenceOrder.lean) |

Theorem 3 uses a common width bound for all finite induced subgraphs as in Section 9. The proof of the reduction works for inputs of any cardinality. Corollary 23 applies to classes of nonempty graphs. Corollary 24 allows copies and extra outputs. The definitions include the empty class and the empty graph. Corollary 25 quantifies over unary colors and vertex tuples of any fixed arities. In the unbounded case one and the same binary formula works at every sample size.

The bundle also includes the consequences for unbounded linear cliquewidth, the bounded classes, [the parity example](Seese/ParityExample.lean) and [elimination of copies for universal classes](Seese/EliminateCopies.lean). [Composition](Seese/CountingComposition.lean) for both logics is proved, including the treatment of residues across copies. A separate [trace-bound proof](Seese/Dependence.lean) gives another way to prove Corollary 25 if one assumes the colored form of the Paszke-Pilipczuk bound. This alternative hypothesis is not used by `paper_results`.

The formalization covers all theorems and corollaries. Some intermediate arguments have different proofs or are used in specialized forms. It does not formalize historical commentary, the equivalence with alternative definitions for infinite graphs, or the open questions. Matching the formal statements to the intended mathematics remains a human check.

## Literature hypotheses

The original `main_results` needs only the first two inputs. The first is used in the activation argument. Only the decidability conclusions need the second.

1. `dmt` gives uniform [square exclusion](Seese/Patterns.lean) for each pair of first-order tests on a monadically dependent matrix family. See [Dreier, Mählmann and Toruńczyk, Definition 5.10 and Lemma 5.11, with Lemmas A.2 and A.3](https://arxiv.org/html/2611.08143v1).
2. `undec` says the [MSO theory of all finite simple graphs](Seese/Decidability.lean) is undecidable. See [Courcelle and Engelfriet, Theorem 5.6](https://www.labri.fr/perso/courcell/Book/TheBook.pdf).

The full bundle has six additional inputs.

| Input | Scope and source |
| --- | --- |
| `expr` | [TreeCoding.ConstructsExpressions](Seese/TreeCoding.lean) gives an MSO encoder for nonempty graphs of bounded cliquewidth. Every accepted output must describe its input. [Siebertz, Theorem 1.1](https://arxiv.org/abs/2611.36387v1) |
| `back` | [TreeCoding.BackwardTranslation](Seese/TreeCoding.lean) gives an effective translation of sentences on labeled trees back through a copying transduction with fixed marks. [Courcelle and Engelfriet, Theorem 7.10](https://www.labri.fr/perso/courcell/Book/TheBook.pdf#page=525) |
| `ce` | [Hierarchy.FromTrees](Seese/Hierarchy.lean) gives a CMSO transduction from trees for each bounded-width class. [Courcelle and Engelfriet, Corollary 7.38(1)](https://www.labri.fr/perso/courcell/Book/TheBook.pdf#page=558) |
| `bo` | [Hierarchy.CountingHierarchy](Seese/Hierarchy.lean) gives the strict counting hierarchy, existence of a representative and agreement up to trees. [Bojańczyk and Ohlmann, Theorem 1.4](https://arxiv.org/pdf/2501.17556#page=4) |
| `linear` | [Hierarchy.LinearDichotomy](Seese/Hierarchy.lean) gives all trees when cliquewidth is bounded and linear cliquewidth is unbounded. [Bojańczyk and Ohlmann, Corollary 1.2(1)](https://arxiv.org/pdf/2501.17556#page=1) |
| `independent` | [Literature.Mahlmann](Seese/DependenceOrder.lean) gives an MSO transduction of all graphs from a monadically MSO-independent class. [Mählmann, Lemma 5.4](https://arxiv.org/pdf/2501.13903#page=20) |

In Corollary 25, the bounded case combines the last input with composition and the strict step from trees to graphs. The binary witness in the unbounded case uses Theorem 1 alone.

## Reproducing the checks

Use the Lean version in `lean-toolchain` and the dependencies in `lake-manifest.json`. With Elan installed, run the following from the project directory.

```sh
lake build Seese
lake env lean Seese.lean
lake env leanchecker Seese
./check-proofs.sh
```

The first build may download several GB. The local `.lake` folder contains dependencies and build products.

The audit rejects any dependency outside its allow-list, including unfinished proofs using `sorry`. For both combined statements the only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The project also provides the first two literature inputs as named axioms for convenient use in individual results. The bundled proof uses the conditional forms throughout.

The last command needs Python 3 and the proof export and checking binaries in the pinned toolchain. It exports `Seese.paper_results` and checks it with `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. The external inputs remain hypotheses throughout replay.

