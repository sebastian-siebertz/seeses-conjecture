module

public import Seese.Theorem13
public import Seese.Countable
public import Seese.UsefulTerms
public import Seese.Literature
public import Seese.TreeCoding
public import Seese.DependenceOrder
public import Seese.EliminateCopies
public import Seese.ParityExample
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

public section

/-- Theorem 13 (Activation orders). The bounds, colors and MSO formulas
    are fixed before the input matrix. Only the unary marks and a witnessing
    order may vary with the matrix. -/
theorem Seese.activation : Seese.Theorem13 :=
  Seese.activation_from_dmt Seese.Literature.dmt26

/-- The height bound we use in Section 8, with the literature input supplied. -/
theorem Seese.patternHeightBound {C : Set Seese.RowMatrix}
    (hC : Seese.MonadicallyDependent C) {m n : ℕ}
    (R : Seese.FO 0 (m + 1)) (T : Seese.FO 0 (n + 1)) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ h w : ℕ, p ≤ w →
      Seese.HasPattern (R.test M) (T.test M) h w → h < p :=
  Seese.SquareExclusion.heightBound (Seese.Literature.dmt26 hC) R T

/-- The two transductions and both decidability implications together.
    The two external facts are explicit parameters. -/
theorem Seese.main_results
    (dmt : ∀ {C : Set Seese.RowMatrix}, Seese.MonadicallyDependent C → Seese.SquareExclusion C)
    (undec : ¬ Seese.DecidableMSOTheory (Set.univ : Set Seese.Graph)) :
    Seese.Theorem13 ∧
    (∀ C : Set Seese.Graph, Seese.UnboundedCliqueWidth C → Seese.TransducesAll C) ∧
    (∀ C : Set Seese.Graph, Seese.DecidableMSOTheory C → ∃ k : ℕ, ∀ G ∈ C, G.WidthLE k) ∧
    (∀ C : Set Seese.BigGraph, ¬ Seese.BoundedOnFiniteParts C → Seese.ExactlyFinite C) ∧
    (∀ C : Set Seese.BigGraph, Seese.DecidableBigTheory C → Seese.BoundedOnFiniteParts C) :=
  let inputs := Seese.inputs_from_dmt dmt
  ⟨Seese.activation_from_dmt dmt, Seese.theorem1_from_literature inputs,
    Seese.finite_corollary_from_literature inputs undec,
    Seese.exactlyFinite_from_literature inputs, Seese.bounded_from_literature inputs undec⟩

namespace Seese

/-- All conclusions of the main theorems and corollaries. Each field is a
mathematical statement, and none of these fields is an additional input. -/
structure PaperResults : Prop where
  activation : Theorem13
  finite : ∀ C : Set Graph, UnboundedCliqueWidth C → TransducesAll C
  finiteDecision : ∀ C : Set Graph, DecidableMSOTheory C → ∃ k, ∀ G ∈ C, G.WidthLE k
  countable : ∀ C : Set BigGraph, ¬ BoundedOnFiniteParts C → ExactlyFinite C
  countableDecision : ∀ C : Set BigGraph, DecidableBigTheory C → BoundedOnFiniteParts C
  expressions : ∀ C : Set Graph, (∀ G ∈ C, Nonempty G.B) → DecidableMSOTheory C →
    TreeCoding.StronglyTreeDefinable C
  hierarchy : Hierarchy.Statement
  dependence : Corollary25
  linear : ∀ C, Hierarchy.UnboundedLinearWidth C → MSOBelow Hierarchy.trees C
  small : ∀ D C, Hierarchy.BoundedOrder D →
    (MSOBelow D C ↔ (Set.Nonempty D → Set.Nonempty C) ∧
      (Hierarchy.HasVertex D → Hierarchy.HasVertex C))
  smallLarge : ∀ D C, Hierarchy.BoundedOrder D → Hierarchy.ArbitrarilyLarge C →
    MSOBelow D C ∧ ¬ CMSOBelow C D
  parity : ∃ φ : PlainCMSO 0 0, ∀ G : Graph,
    φ.holds G.asMatrix Fin.elim0 Fin.elim0 ↔ Nat.card G.B % 2 = 0
  noParity : ¬ ∃ φ : PlainMSO 0 0, ∀ G : Graph, (∀ x y, ¬ G.E x y) →
    (φ.holds G.asMatrix Fin.elim0 Fin.elim0 ↔ Nat.card G.B % 2 = 0)
  removeCopies : ∀ C : Set Graph, MSOBelow Set.univ C → TransducesAll C

/-- The two original literature hypotheses remain separate from the six
inputs used for Section 10. No literature axiom occurs in the proof term. -/
theorem paper_results
    (dmt : ∀ {C : Set RowMatrix}, MonadicallyDependent C → SquareExclusion C)
    (undec : ¬ DecidableMSOTheory (Set.univ : Set Graph))
    (expr : TreeCoding.ConstructsExpressions)
    (back : TreeCoding.BackwardTranslation)
    (ce : Hierarchy.FromTrees)
    (bo : Hierarchy.CountingHierarchy)
    (linear : Hierarchy.LinearDichotomy)
    (independent : Literature.Mahlmann) : PaperResults := by
  obtain ⟨activate, finite, decidableTheory, exactOutputs, bigDecision⟩ :=
    main_results dmt undec
  exact {
    activation := activate
    finite := finite
    finiteDecision := decidableTheory
    countable := exactOutputs
    countableDecision := bigDecision
    expressions := trees_from_literature decidableTheory expr back
    hierarchy := Hierarchy.hierarchy_from_literature finite ce bo
    dependence := corollary25_from_literature finite independent ce bo.strict
    linear := Hierarchy.trees_of_unbounded_linear finite linear
    small := fun _ _ h => Hierarchy.bounded_iff h
    smallLarge := fun _ _ => Hierarchy.bounded_strictly_below_large
    parity := ⟨Edgeless.evenSentence, Edgeless.even_iff⟩
    noParity := Edgeless.no_parity
    removeCopies := fun _ => copies_eliminated
  }

end Seese

#print axioms Seese.paper_results
#print axioms Seese.trees_from_literature
#print axioms Seese.Hierarchy.hierarchy_from_literature
#print axioms Seese.Hierarchy.trees_of_unbounded_linear
#print axioms Seese.corollary25_from_literature
#print axioms Seese.dependence_from_literature
#print axioms Seese.MSOBelow.trans
#print axioms Seese.CMSOBelow.trans
#print axioms Seese.copies_eliminated
#print axioms Seese.Edgeless.no_parity
#print axioms Seese.theorem1
#print axioms Seese.finite_corollary
#print axioms Seese.countable_transduction
#print axioms Seese.countable_corollary
#print axioms Seese.main_results
#print axioms Seese.requireBefore_increasing
#print axioms Seese.HasPattern.square
#print axioms Seese.SquareExclusion.heightBound
#print axioms Seese.patternHeightBound
#print axioms Seese.RuleFormula.choose
#print axioms Seese.Term.Separates.uniform
#print axioms Seese.SquareExclusion.usefulExamples
#print axioms Seese.Rival.uniform_rival
#print axioms Seese.Collision.separates_of_search
#print axioms Seese.SquareExclusion.descriptions
#print axioms Seese.SquareExclusion.useful_terms
#print axioms Seese.activation_from_dmt
#print axioms Seese.activation

/- Audit the complete proof dependencies, including those in imported files.
   Record the allowed literature inputs separately for each checked result. -/
run_cmd do
  let foundations := #[``propext, ``Classical.choice, ``Quot.sound]
  let checks : Array (Lean.Name × Array Lean.Name) := #[
    (``Seese.paper_results, #[]),
    (``Seese.trees_from_literature, #[]),
    (``Seese.Hierarchy.hierarchy_from_literature, #[]),
    (``Seese.Hierarchy.trees_of_unbounded_linear, #[]),
    (``Seese.corollary25_from_literature, #[]),
    (``Seese.dependence_from_literature, #[]),
    (``Seese.MSOBelow.trans, #[]),
    (``Seese.CMSOBelow.trans, #[]),
    (``Seese.copies_eliminated, #[]),
    (``Seese.Edgeless.no_parity, #[]),
    (``Seese.main_results, #[]),
    (``Seese.inputs_from_dmt, #[]),
    (``Seese.finite_from_literature, #[]),
    (``Seese.exactlyFinite_of_finiteParts, #[]),
    (``Seese.theorem1, #[``Seese.Literature.dmt26]),
    (``Seese.countable_transduction, #[``Seese.Literature.dmt26]),
    (``Seese.finite_corollary, #[``Seese.Literature.dmt26, ``Seese.Literature.finiteGraphTheoryUndecidable]),
    (``Seese.countable_corollary, #[``Seese.Literature.dmt26, ``Seese.Literature.finiteGraphTheoryUndecidable]),
    (``Seese.requireBefore_increasing, #[]),
    (``Seese.HasPattern.square, #[]),
    (``Seese.SquareExclusion.heightBound, #[]),
    (``Seese.RuleFormula.choose, #[]),
    (``Seese.Term.Separates.uniform, #[]),
    (``Seese.SquareExclusion.usefulExamples, #[]),
    (``Seese.Rival.uniform_rival, #[]),
    (``Seese.Collision.separates_of_search, #[]),
    (``Seese.SquareExclusion.descriptions, #[]),
    (``Seese.SquareExclusion.useful_terms, #[]),
    (``Seese.activation_from_dmt, #[]),
    (``Seese.activation, #[``Seese.Literature.dmt26]),
    (``Seese.patternHeightBound, #[``Seese.Literature.dmt26])]
  for (decl, cited) in checks do
    for ax in ← Lean.collectAxioms decl do
      unless foundations.contains ax || cited.contains ax do
        throwError "{decl} depends on an unexpected axiom {ax}"

