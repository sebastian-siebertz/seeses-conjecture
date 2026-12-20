module

public import Seese.Theorem1
public import Seese.Decidability

public section

namespace Seese

theorem finite_corollary_from_literature (inputs : FiniteInputs)
    (undec : ¬ DecidableMSOTheory (Set.univ : Set Graph))
    (C : Set Graph) (dec : DecidableMSOTheory C) :
    ∃ k : ℕ, ∀ G ∈ C, G.WidthLE k := by
  by_contra h
  exact (theorem1_from_literature inputs C h).undecidable_of undec dec

/-- Corollary 2. A decision algorithm for the MSO theory of a class
of finite graphs implies a uniform bound on cliquewidth. -/
theorem finite_corollary (C : Set Graph) (dec : DecidableMSOTheory C) :
    ∃ k : ℕ, ∀ G ∈ C, G.WidthLE k :=
  finite_corollary_from_literature Literature.inputs
    Literature.finiteGraphTheoryUndecidable C dec

end Seese

#print axioms Seese.theorem1_from_literature
#print axioms Seese.finite_corollary_from_literature
#print axioms Seese.finite_corollary
