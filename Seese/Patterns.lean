module

public import Seese.MatrixLogic

/-! The two tests from Lemma 21 and the part of the argument after the citation. -/

@[expose] public section

namespace Seese

/-- A rectangular array. Each cell is one point. Earlier tests are unrestricted. -/
def HasPattern {U Y B : Type} (R : U → B → Prop) (T : Y → B → Prop)
    (h w : ℕ) : Prop :=
  ∃ (u : Fin h → U) (y : Fin w → Y) (d : Fin h → Fin w → B),
    ∀ r s, R (u r) (d r s) ∧ T (y s) (d r s) ∧
      (∀ r' > r, ¬ R (u r') (d r s)) ∧
      (∀ s' > s, ¬ T (y s') (d r s))

/-- The bound may depend on the family and both formulas. It is chosen before
    the matrix and before any values for the parameter tuples. -/
def SquareExclusion (C : Set RowMatrix) : Prop :=
  ∀ {m n : ℕ} (R : FO 0 (m + 1)) (T : FO 0 (n + 1)),
    ∃ p : ℕ, ∀ M ∈ C, ¬ HasPattern (R.test M) (T.test M) p p

/-- Take the first p rows and columns. This step does not use a literature axiom. -/
theorem HasPattern.square {U Y B : Type} {R : U → B → Prop} {T : Y → B → Prop}
    {h w p : ℕ} (a : HasPattern R T h w) (hp : p ≤ h) (wp : p ≤ w) :
    HasPattern R T p p := by
  obtain ⟨u, y, d, H⟩ := a
  refine ⟨fun i => u (Fin.castLE hp i), fun j => y (Fin.castLE wp j),
    fun i j => d (Fin.castLE hp i) (Fin.castLE wp j), ?_⟩
  intro i j
  obtain ⟨hr, ht, hrs, hts⟩ := H (Fin.castLE hp i) (Fin.castLE wp j)
  exact ⟨hr, ht, fun i' hi => hrs (Fin.castLE hp i') hi,
    fun j' hj => hts (Fin.castLE wp j') hj⟩

/-- In the search in Lemma 21, the width is fixed and we bound the height. -/
theorem SquareExclusion.heightBound {C : Set RowMatrix} (hC : SquareExclusion C)
    {m n : ℕ} (R : FO 0 (m + 1)) (T : FO 0 (n + 1)) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ h w : ℕ, p ≤ w →
      HasPattern (R.test M) (T.test M) h w → h < p := by
  obtain ⟨q, hq⟩ := hC R T
  refine ⟨q + 1, Nat.zero_lt_succ _, ?_⟩
  intro M hM h w hw a
  apply Nat.lt_of_not_ge
  intro hh
  exact hq M hM (a.square (Nat.le_of_succ_le hh) (Nat.le_of_succ_le hw))

end Seese
