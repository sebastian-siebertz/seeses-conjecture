# Seese's conjecture is true

**Graph classes with decidable MSO theory have bounded cliquewidth**

Sebastian Siebertz

[Read the paper (PDF)](paper/Seeses-Conjecture.pdf) · [LaTeX source](paper/seese-finite.tex) · [Lean statements](Seese.lean) · [Verification guide](VERIFICATION.md)

The paper proves that every class of finite graphs of unbounded cliquewidth admits a single monadic second-order transduction that produces all finite graphs. It follows that every class of finite graphs with a decidable MSO theory has bounded cliquewidth. The paper also treats countably infinite graphs.

[Version 1.0.0 on Zenodo](https://doi.org/10.5281/zenodo.25441719) · [GitHub release](https://github.com/sebastian-siebertz/seeses-conjecture/releases/tag/v1.0.0)

## What Lean checks

Start with [Seese.lean](Seese.lean). The theorem `Seese.main_results` gives the main results under two hypotheses from the literature. The theorem `Seese.paper_results` includes the further consequences and uses eight literature hypotheses in total.

The [verification guide](VERIFICATION.md) matches each theorem and corollary to its Lean statement and lists the assumptions and their sources. The literature results are explicit inputs to the proofs. Readers can inspect both the assumptions and the formal statements independently of the proofs.

## Check the proofs

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root.

```sh
lake build Seese
lake env lean Seese.lean
lake env leanchecker Seese
```

The first build downloads dependencies and may take some time. The project pins Lean and Mathlib to version 4.37.1. For a further check with five proof checkers, see [Reproducing the checks](VERIFICATION.md#reproducing-the-checks).

## Build the paper

The [main file](paper/seese-finite.tex) loads the [sections](paper/sections), [figures](paper/figures), [preamble](paper/preamble.tex) and [references](paper/references.tex). With a full TeX Live installation, run

```sh
cd paper
latexmk -pdf seese-finite.tex
```

## Citation and rights

Sebastian Siebertz. *Graph classes with decidable MSO theory have bounded cliquewidth - Seese's conjecture is true*. Preprint, 2026.

The [Apache License 2.0](LICENSE) applies to the Lean code and checking scripts. The paper, its LaTeX source and figures are copyright © 2026 Sebastian Siebertz. All rights to the paper are reserved.
