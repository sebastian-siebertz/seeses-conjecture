module

public import Seese.RivalTerms
public import Seese.CollisionTrials

/-! Term implementation of the inner search of Section 8.2. The bound
depends on the region formula and the family of matrices. -/
@[expose] public section

namespace Seese.Collision

open Term

/-- A fixed list of terms works on every input, simultaneously for all
instantiations of the region formula by previously known rows. -/
theorem division_terms {I : Type} [Finite I]
    {F : ∀ M : RowMatrix, (I → M.B) → Set M.B} {C : Set RowMatrix}
    (hC : SquareExclusion C) (hf : FO.DefSet F) (l : List Term) :
    ∃ qs : List Term, ∀ M ∈ C, ∀ r, M.ActivationOrder r →
      ∀ a ∈ M.V, ∀ b, Same qs M r a b →
      ∀ u : I → M.B, (∀ j, u j ∈ known l M r a) →
        ∃ B ⊆ known qs M r a, ∃ p, 0 < p ∧ ∃ stages, DivisionSearch M r a b (F M u) B p stages := by
  apply compiled_divisions (Rival.answer_terms hC) hf _ l
  obtain ⟨p,hp,trials⟩ := hidden_trials hC hf
  refine ⟨p,hp,?_⟩
  intro prev
  obtain ⟨qs,hqs⟩ := trials prev
  exact ⟨qs,fun M hm r inj a u hu => hqs M hm r inj a u hu (4*p)⟩

end Seese.Collision
