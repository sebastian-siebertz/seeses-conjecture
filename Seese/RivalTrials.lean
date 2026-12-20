module

public import Seese.TrialTerms
public import Seese.FODivision

/-! Term witnesses for the signed entry trials in Lemma 22. -/
@[expose] public section

namespace Seese.Rival

open Term

theorem trial_terms {I : Type} [Finite I] {C : Set RowMatrix} (hC : SquareExclusion C)
    {R : ∀ M : RowMatrix, (I → M.B) → M.B → Prop} (hR : FO.DefTest R) :
    ∃ p : ℕ, 0 < p ∧ ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
      ∀ r : M.B → ℕ, Function.Injective r → ∀ a, ∀ n (e : Fin n → Σ _ : Bool, M.B),
        (∀ j, (e j).2 ∈ known l M r a) →
        KnowsTrials (R M) (test M) e p (known l' M r a) := by
  let R' := fun (M : RowMatrix) (_ : Empty → M.B) => R M
  let T' := fun (M : RowMatrix) (_ : Empty → M.B) => test M
  let allow := fun (M : RowMatrix) (S : Set M.B) (e : Σ _ : Bool, M.B) => e.2 ∈ S
  have avail : ∀ i, Trial.Ready C R' (fun M w => T' M w i)
      (fun M S y => allow M S ⟨i,y⟩) := by
    intro i
    apply Trial.ready (dx := fun M (u : I → M.B) => u)
      (dy := fun M (v : Unit → M.B) => v ()) hC
    · exact hR.reindex Sum.inr
    · exact (Collision.bit_fo (some (.inr () : Empty ⊕ Unit)) none i).neg
    · exact fun _ u => ⟨u,rfl⟩
    · exact fun _ y => ⟨fun _ => y,rfl⟩
    · exact fun _ _ y hy => ⟨fun _ => y,rfl,fun _ => hy⟩
  obtain ⟨p,hp,h⟩ := Trial.all_trials (A := Bool) (V := fun M _ => M.B)
    (R := R') (tests := T') (allowed := allow) avail
  refine ⟨p,hp,?_⟩
  intro l
  obtain ⟨l',hl⟩ := h l
  exact ⟨l',fun M hM r hr a => hl M hM r hr a Empty.elim (fun k => Empty.elim k)⟩

end Seese.Rival
