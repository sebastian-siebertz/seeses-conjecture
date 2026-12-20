module

public import Seese.FODivision
public import Seese.Paths

/-! The two formulas used to give a uniform bound on the number of divisions. -/

@[expose] public section

namespace Seese.Collision

open FO

theorem separated_fo :
    DefTest (fun (M : RowMatrix) (v : Bool → M.B) => Separated M (v false, v true)) :=
  (bit_eq_fo none (some false) (some true)).neg

theorem rowTest_fo (j : Bool) :
    DefTest (fun (M : RowMatrix) (v : Unit → M.B) => RowTest M j (v ())) :=
  bit_fo (none : Option Unit) (some ()) j

/-- A region at depth n is determined by the n known columns used on its
    path and a choice of one bit for each column. -/
def region {n : ℕ} (bits : Fin n → Bool) (M : RowMatrix) (u : Fin n → M.B) : Set M.B :=
  {y | ∀ i, bit M y (u i) = bits i}

theorem region_fo {n : ℕ} (bits : Fin n → Bool) : DefSet (region bits) :=
  Definable.fin_all (n := n) (fun i => bit_fo none (some i) (bits i))

/-- The order on the columns below is their order of use on a path. -/
theorem Region.presentation {M : RowMatrix} {A : ℕ → Set M.B} {n : ℕ} {F : Set M.B}
    (h : Region M A n F) :
    ∃ (bits : Fin n → Bool) (u : Fin n → M.B),
      (∀ i, u i ∈ A i.val) ∧ F = region bits M u := by
  induction h with
  | start =>
    refine ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    exact Set.ext fun _ => ⟨fun _ i => i.elim0, fun _ => Set.mem_univ _⟩
  | @step i F c j _ hc _ ih =>
    obtain ⟨bits, u, hu, rfl⟩ := ih
    refine ⟨Fin.lastCases (motive := fun _ => Bool) j bits,
      Fin.lastCases (motive := fun _ => M.B) c u, ?_, ?_⟩
    · intro t
      cases t using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last, Fin.val_last] using hc
      | cast t => simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using hu t
    · apply Set.ext
      intro y
      constructor
      · rintro ⟨hy, hbit⟩ t
        cases t using Fin.lastCases with
        | last => simpa only [Fin.lastCases_last] using hbit
        | cast t => simpa only [Fin.lastCases_castSucc] using hy t
      · intro ha
        exact ⟨fun t => by simpa only [Fin.lastCases_castSucc] using ha t.castSucc,
          by simpa only [Fin.lastCases_last] using ha (Fin.last i)⟩

/-- All bit patterns can be listed before the matrix is given. -/
def bitPatterns : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n+1 => [false, true].flatMap fun b => (bitPatterns n).map (fun v => prepend b v)

theorem mem_bitPatterns {n : ℕ} (bits : Fin n → Bool) : bits ∈ bitPatterns n := by
  induction n with
  | zero =>
    rw [bitPatterns, List.mem_singleton]
    exact funext fun i => i.elim0
  | succ n ih =>
    rw [bitPatterns, List.mem_flatMap]
    refine ⟨bits 0, by cases bits 0 <;> simp,
      List.mem_map.mpr ⟨fun i => bits i.succ, ih _, ?_⟩⟩
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [prepend]

end Seese.Collision
