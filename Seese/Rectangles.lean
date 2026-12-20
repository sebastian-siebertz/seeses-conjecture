module

public import Seese.Patterns

/-! Section 8, Lemma 21. For fixed column parameters we maximize the height
of a rectangle. A maximal rectangle meets every set that could supply a row. -/

@[expose] public section

namespace Seese

variable {U Y B : Type} {h p : ℕ} {R : U → B → Prop} {T : Y → B → Prop}

/-- Column parameters y are known, row parameters x are chosen in the search. -/
def Rectangle (R : U → B → Prop) (T : Y → B → Prop) (y : Fin p → Y)
    (x : Fin h → U) (d : Fin h → Fin p → B) : Prop :=
  ∀ r s, R (x r) (d r s) ∧ T (y s) (d r s) ∧
    (∀ r' > r, ¬ R (x r') (d r s)) ∧ (∀ s' > s, ¬ T (y s') (d r s))

/-- Witnesses that a given set R u can supply the points of a new row.
Only later columns have to fail. -/
def SuppliesRow (R : U → B → Prop) (T : Y → B → Prop) (y : Fin p → Y) (u : U) : Prop :=
  ∀ s, ∃ z, R u z ∧ T (y s) z ∧ ∀ s' > s, ¬ T (y s') z

variable {y : Fin p → Y} {x : Fin h → U} {d : Fin h → Fin p → B}

/-- Append one row, preserving the order of the old rows. -/
theorem Rectangle.extend (rect : Rectangle R T y x d) {u : U}
    (row : SuppliesRow R T y u) (miss : ∀ r s, ¬ R u (d r s)) :
    ∃ (x' : Fin (h+1) → U) (d' : Fin (h+1) → Fin p → B), Rectangle R T y x' d' := by
  let z := fun s => Classical.choose (row s)
  refine ⟨Fin.lastCases (motive := fun _ => U) u x,
    Fin.lastCases (motive := fun _ => Fin p → B) z d, ?_⟩
  intro r s
  induction r using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    obtain ⟨hr, ht, hts⟩ := Classical.choose_spec (row s)
    refine ⟨hr, ht, ?_, hts⟩
    intro r' hlt
    have := r'.isLt
    change h < r'.val at hlt
    omega
  | cast r =>
    simp only [Fin.lastCases_castSucc]
    obtain ⟨hr, ht, hrs, hts⟩ := rect r s
    refine ⟨hr, ht, ?_, hts⟩
    intro r'
    induction r' using Fin.lastCases with
    | last =>
      intro _
      rw [Fin.lastCases_last]
      exact miss r s
    | cast r' =>
      intro hlt
      rw [Fin.lastCases_castSucc]
      exact hrs r' hlt

/-- The extra inequality makes the search bound explicit. -/
def MaxRectangle (R : U → B → Prop) (T : Y → B → Prop) (y : Fin p → Y)
    (x : Fin h → U) (d : Fin h → Fin p → B) : Prop :=
  Rectangle R T y x d ∧ h < p ∧
  ∀ (k : ℕ) (x' : Fin k → U) (d' : Fin k → Fin p → B), Rectangle R T y x' d' → k ≤ h

theorem MaxRectangle.hit (rect : MaxRectangle R T y x d) {u : U}
    (row : SuppliesRow R T y u) : ∃ r s, R u (d r s) := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨x', d', newRect⟩ := rect.1.extend row fun r s hr => miss ⟨r,s,hr⟩
  exact Nat.not_succ_le_self h (rect.2.2 _ x' d' newRect)

private theorem attained_max {P : ℕ → Prop} (hz : P 0) (n : ℕ) :
    ∃ k, P k ∧ ∀ m ≤ n, P m → m ≤ k := by
  induction n with
  | zero => exact ⟨0,hz,fun _ h _ => h⟩
  | succ n ih =>
    by_cases hn : P (n+1)
    · exact ⟨n+1,hn,fun _ h _ => h⟩
    obtain ⟨k, hk, htop⟩ := ih
    refine ⟨k,hk,?_⟩
    intro m hm hm'
    have hne : m ≠ n + 1 := fun h => hn (h ▸ hm')
    exact htop m (by omega) hm'

/-- The choice of a maximum rectangle uses only the column parameters, never
the hidden tuple u. In particular it works for every possible u simultaneously. -/
theorem exists_maxRectangle (excl : ¬ HasPattern R T p p) (y : Fin p → Y) :
    ∃ (h : ℕ) (x : Fin h → U) (d : Fin h → Fin p → B), MaxRectangle R T y x d := by
  let P := fun k => ∃ (x : Fin k → U) (d : Fin k → Fin p → B), Rectangle R T y x d
  have hz : P 0 := ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r⟩
  have bound : ∀ k, P k → k < p := by
    rintro k ⟨x,d,rect⟩
    have pat : HasPattern R T k p := ⟨x,y,d,rect⟩
    exact Nat.lt_of_not_ge fun h => excl (pat.square h (Nat.le_refl p))
  obtain ⟨h,hh,htop⟩ := attained_max hz p
  have hlt := bound h hh
  obtain ⟨x,d,rect⟩ := hh
  refine ⟨h,x,d,rect,hlt,?_⟩
  intro k x' d' rect'
  have hk : P k := ⟨x',d',rect'⟩
  exact htop k (Nat.le_of_lt (bound k hk)) hk

end Seese
