module

public import Seese.Descriptions
public import Seese.Outer
public import Seese.DivisionTerms

/-! Theorem 13 of seese-finite.tex. This module imports no literature axioms.
    Its only combinatorial hypothesis on the family is the uniform exclusion
    of square patterns for each pair of first-order formulas. -/

public section

namespace Seese

theorem SquareExclusion.separatingTerms {C : Set RowMatrix} (hC : SquareExclusion C) :
    ∃ l, Term.Separates l C := by
  obtain ⟨q,pos,trials⟩ := Collision.separated_trials hC
  refine Collision.separates_of_search (C := C) pos trials ?_
  intro i bits l
  exact Collision.division_terms hC (Collision.region_fo bits) l

/-- The activation theorem with the external result as an explicit hypothesis. -/
theorem SquareExclusion.descriptions {C : Set RowMatrix} (hC : SquareExclusion C)
    (orders : ∀ M ∈ C, ∃ r, M.ActivationOrder r) : UniformDescriptions C := by
  obtain ⟨_,sep⟩ := hC.separatingTerms
  exact sep.uniform orders

/-- The entire theorem, with the precise literature statement as a hypothesis.
    This version can be checked by kernels that prohibit custom axioms. -/
theorem activation_from_dmt
    (dmt : ∀ {C : Set RowMatrix}, MonadicallyDependent C → SquareExclusion C) :
    Theorem13 := by
  intro C hC orders
  exact SquareExclusion.descriptions (dmt hC) orders

end Seese
