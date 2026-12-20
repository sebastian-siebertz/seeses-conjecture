module

public import Seese.TrialTerms
public import Seese.FOPaths

/-! Term witnesses for the two uses of Lemma 21 in Section 8.2.
The outer bound is chosen before the number of columns defining the region.
The inner bound may then depend on the formula defining that region. -/

@[expose] public section

namespace Seese.Collision

open Term

variable {C : Set RowMatrix}

private def pair (M : RowMatrix) (v : Bool → M.B) := (v false, v true)

private theorem pair_surj (M : RowMatrix) : Function.Surjective (pair M) := by
  rintro ⟨x,y⟩
  exact ⟨fun i => if i then y else x, rfl⟩

/-- At the end of each path the examples are single columns. The two hidden
targets are not available to the formulas that choose the trial entries. -/
theorem separated_trials (hC : SquareExclusion C) :
    ∃ q : ℕ, 0 < q ∧ ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
      ∀ r : M.B → ℕ, Function.Injective r → ∀ a, ∀ n (e : Fin n → Σ _ : Bool, M.B),
        (∀ j, (e j).2 ∈ known l M r a) →
        KnowsTrials (Separated M) (RowTest M) e q (known l' M r a) := by
  let R := fun (M : RowMatrix) (_ : Empty → M.B) => Separated M
  let T := fun (M : RowMatrix) (_ : Empty → M.B) => RowTest M
  let allow := fun (M : RowMatrix) (S : Set M.B) (e : Σ _ : Bool, M.B) => e.2 ∈ S
  have avail : ∀ i, Trial.Ready C R (fun M w => T M w i)
      (fun M S y => allow M S ⟨i,y⟩) := by
    intro i
    apply Trial.ready (dx := pair) (dy := fun M (v : Unit → M.B) => v ()) hC
    · exact separated_fo.reindex Sum.inr
    · exact (rowTest_fo i).reindex Sum.inr
    · exact pair_surj
    · exact fun _ y => ⟨fun _ => y,rfl⟩
    · exact fun _ _ y hy => ⟨fun _ => y,rfl,fun _ => hy⟩
  obtain ⟨p,hp,h⟩ := Trial.all_trials (A := Bool) (V := fun M _ => M.B)
    (R := R) (tests := T) (allowed := allow) avail
  refine ⟨p,hp,?_⟩
  intro l
  obtain ⟨l',hl⟩ := h l
  exact ⟨l',fun M hM r hr a => hl M hM r hr a Empty.elim (fun k => Empty.elim k)⟩

/-- For a fixed region the same trial list handles both forms of restriction.
Only the parameters defining the region and the examples must be known. -/
theorem hidden_trials {K : Type} [Finite K] (hC : SquareExclusion C)
    {F : ∀ M : RowMatrix, (K → M.B) → Set M.B} (hf : FO.DefSet F) :
    ∃ p : ℕ, 0 < p ∧ ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
      ∀ r : M.B → ℕ, Function.Injective r → ∀ (a : M.B) (u : K → M.B),
        (∀ k, u k ∈ known l M r a) → ∀ n (e : Fin n → Σ j, Params M j),
          (∀ j, Available M (known l M r a) (e j)) →
          KnowsTrials (Hidden M (F M u)) (Test M (F M u)) e p (known l' M r a) := by
  apply Trial.all_trials (A := Bool ⊕ Bool) (V := Params)
    (R := fun M u => Hidden M (F M u)) (tests := fun M u => Test M (F M u))
    (allowed := Available)
  rintro (i | i)
  · apply Trial.ready (dx := pair) (dy := fun M (v : Unit → M.B) => v ()) hC
    · exact hidden_fo hf
    · exact test_inl_fo hf i
    · exact pair_surj
    · exact fun _ y => ⟨fun _ => y,rfl⟩
    · exact fun _ _ y hy => ⟨fun _ => y,rfl,fun _ => hy⟩
  · apply Trial.ready (dx := pair) (dy := pair) hC
    · exact hidden_fo hf
    · exact test_inr_fo hf i
    · exact pair_surj
    · exact pair_surj
    · intro M S y hy
      change M.B × M.B at y
      change y.1 ∈ S ∧ y.2 ∈ S at hy
      refine ⟨fun b => if b then y.2 else y.1,rfl,?_⟩
      intro b
      cases b
      · exact hy.1
      · exact hy.2

end Seese.Collision
