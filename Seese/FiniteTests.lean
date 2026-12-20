module

public import Seese.HitList

/-! Uniformity of the bounds in Lemma 21. Choose a single square size
for a finite list of first-order tests of possibly different arities,
and for both bits. This step uses square exclusion as an explicit hypothesis. -/

@[expose] public section

namespace Seese

/-- A column test of any fixed arity, with the column in slot zero. -/
structure TestFormula where
  arity : ℕ
  formula : FO 0 (arity + 1)

/-- The signed formula holds on points with the excluded bit. -/
def TestFormula.signed (t : TestFormula) (b : Bool) : FO 0 (t.arity + 1) :=
  if b then t.formula else .neg t.formula

theorem TestFormula.signed_spec (t : TestFormula) (b : Bool) (M : RowMatrix)
    (y : Fin t.arity → M.B) (z : M.B) :
    (t.signed b).test M y z ↔ (t.formula.test M y z ↔ b = true) := by
  cases b <;> simp [TestFormula.signed, FO.test, FO.holds]

variable {I : Type} {m : ℕ} {C : Set RowMatrix}

/-- Each original formula gives rise to two signed tests. -/
def signedPalette (l : List I) : List (I × Bool) :=
  l.map (fun i => (i,true)) ++ l.map (fun i => (i,false))

theorem signedPalette_length (l : List I) : (signedPalette l).length = 2 * l.length := by
  simp [signedPalette,Nat.two_mul]

theorem signedPalette_full {l : List I} (hall : ∀ i, i ∈ l) (j : I × Bool) :
    j ∈ signedPalette l := by
  obtain ⟨i,b⟩ := j
  cases b <;> simp [signedPalette,hall]

def testFamily (T : I → TestFormula) (M : RowMatrix)
    (j : I × Bool) : (Fin (T j.1).arity → M.B) → M.B → Prop :=
  ((T j.1).signed j.2).test M

/-- Take the maximum of finitely many square bounds before choosing a matrix. -/
theorem SquareExclusion.common (hC : SquareExclusion C)
    (R : FO 0 (m+1)) (T : I → TestFormula) (l : List I) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ i ∈ l, ¬ HasPattern (R.test M) ((T i).formula.test M) p p := by
  induction l with
  | nil => exact ⟨1,Nat.zero_lt_succ _,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons i l ih =>
    obtain ⟨p,hp,excl⟩ := ih
    obtain ⟨q,hq⟩ := hC R (T i).formula
    refine ⟨max p q,by omega,?_⟩
    intro M hM j hj rect
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hq M hM (rect.square (by omega) (by omega))
    · exact excl M hM j hj (rect.square (by omega) (by omega))

theorem SquareExclusion.signedCommon (hC : SquareExclusion C)
    (R : FO 0 (m+1)) (T : I → TestFormula) (l : List I) (hall : ∀ i, i ∈ l) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ j, ¬ HasPattern (R.test M) (testFamily T M j) p p := by
  let S := fun j : I × Bool => TestFormula.mk (T j.1).arity ((T j.1).signed j.2)
  obtain ⟨p,hp,hexcl⟩ := hC.common R S (signedPalette l)
  exact ⟨p,hp,fun M hM j => hexcl M hM j (signedPalette_full hall j)⟩

/-- The uniform first-order instance of the combinatorial conclusion of
Lemma 21. The threshold 2mp is fixed before the input matrix and the examples.
The length bound depends on the number n of examples but never on the matrix.
The output list is chosen before the unknown parameters u. -/
theorem SquareExclusion.usefulExamples (hC : SquareExclusion C)
    (R : FO 0 (m+1)) {q : ℕ} (T : Fin q → TestFormula) (hq : 0 < q) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ (n : ℕ)
      (e : Fin n → Σ j : Fin q × Bool, Fin (T j.1).arity → M.B),
      ∃ l : List M.B, l.length ≤ 2 * q * (n^p * (p*p)) ∧
        (∀ z ∈ l, CandidatePoint (R.test M) (testFamily T M) e z) ∧
        ∀ (u : Fin m → M.B) (s : List (Fin n)), s.Pairwise (· < ·) →
          2 * q * p ≤ s.length → (∀ j ∈ s, Useful (R.test M) (testFamily T M) e u j) →
          ∃ z ∈ l, R.test M u z ∧ ∃ j, Rejects (testFamily T M) (e j) z := by
  obtain ⟨p,hp,hexcl⟩ := hC.signedCommon R T (List.finRange q) List.mem_finRange
  refine ⟨p,hp,?_⟩
  intro M hM n e
  obtain ⟨l,hsize,hpts,hit⟩ := bounded_hit_list (signedPalette (List.finRange q))
    (signedPalette_full List.mem_finRange) (hexcl M hM) e
  rw [signedPalette_length,List.length_finRange] at hsize hit
  refine ⟨l,hsize,hpts,?_⟩
  intro u s hs hlarge hu
  have hpos := Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ 1) hq) hp
  exact hit u s hs (Nat.lt_of_lt_of_le hpos hlarge) hlarge hu

end Seese
