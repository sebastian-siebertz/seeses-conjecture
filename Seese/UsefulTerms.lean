module

public import Seese.TrialTerms
public import Seese.FiniteTests

/-! Term-level version of Lemma 21 for a finite nonempty family of tests.
The threshold is chosen before the input list. The resulting terms use
no hidden parameters. They work for every sequence of examples whose
parameters can be read from the input list. -/

@[expose] public section

namespace Seese
open Term

theorem SquareExclusion.useful_terms {C : Set RowMatrix} (hC : SquareExclusion C)
    {m q : ℕ} (R : FO 0 (m+1)) (T : Fin q → TestFormula) (hq : 0 < q) :
    ∃ p : ℕ, 0 < p ∧ ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
      ∀ r : M.B → ℕ, Function.Injective r → ∀ a : M.B, ∀ n : ℕ,
      ∀ e : Fin n → Σ j : Fin q × Bool, Fin (T j.1).arity → M.B,
        (∀ j s, (e j).2 s ∈ known l M r a) →
        ∀ (u : Fin m → M.B) (s : List (Fin n)), s.Pairwise (· < ·) →
          2*q*p ≤ s.length → (∀ j ∈ s, Useful (R.test M) (testFamily T M) e u j) →
          ∃ z ∈ known l' M r a, R.test M u z ∧ ∃ j, Rejects (testFamily T M) (e j) z := by
  let R' := fun (M : RowMatrix) (_ : Empty → M.B) => R.test M
  let T' := fun (M : RowMatrix) (_ : Empty → M.B) => testFamily T M
  let V := fun (M : RowMatrix) (j : Fin q × Bool) => Fin (T j.1).arity → M.B
  let allow := fun (M : RowMatrix) (S : Set M.B) (e : Σ j, V M j) => ∀ s, e.2 s ∈ S
  have avail : ∀ i, Trial.Ready C R' (fun M w => T' M w i)
      (fun M S y => allow M S ⟨i,y⟩) := by
    intro i
    apply Trial.ready (dx := fun M (u : Fin m → M.B) => u)
      (dy := fun M (v : Fin (T i.1).arity → M.B) => v) hC
    · exact (FO.DefTest.fromFO R).reindex Sum.inr
    · exact (FO.DefTest.fromFO ((T i.1).signed i.2)).reindex Sum.inr
    · exact fun _ u => ⟨u,rfl⟩
    · exact fun _ y => ⟨y,rfl⟩
    · exact fun _ _ y hy => ⟨y,rfl,hy⟩
  obtain ⟨p,hp,h⟩ := Trial.all_trials (A := Fin q × Bool) (V := V)
    (R := R') (tests := T') (allowed := allow) avail
  refine ⟨p,hp,?_⟩
  intro l
  obtain ⟨l',hl⟩ := h l
  refine ⟨l',?_⟩
  intro M hM r hr a n e knownParams u s hs hlarge hu
  have trials := hl M hM r hr a Empty.elim (fun k => Empty.elim k) n e knownParams
  have hpos := Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ 1) hq) hp
  exact useful_hit_sublist (signedPalette (List.finRange q))
    (signedPalette_full List.mem_finRange) s hs (Nat.lt_of_lt_of_le hpos hlarge)
    (by simpa only [signedPalette_length,List.length_finRange] using hlarge)
    trials hu

end Seese
