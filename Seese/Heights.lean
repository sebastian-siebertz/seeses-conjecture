module

public import Seese.MinimaDefs

/-! The maximum height argument in Lemma 20. -/

@[expose] public section

namespace Seese

variable {B I : Type*} {r : B → ℕ} {P : B → Set B → Prop} {F : I → Set B}

/-- In a nonempty family, a natural-valued cost attains its minimum. -/
private theorem least_cost {A : Type*} (cost : A → ℕ) {Q : A → Prop} (hq : ∃ a, Q a) :
    ∃ a, Q a ∧ ∀ b, Q b → cost a ≤ cost b := by
  obtain ⟨a, ha⟩ := hq
  induction a using (measure cost).wf.induction with
  | h a ih =>
    by_cases h : ∃ b, Q b ∧ cost b < cost a
    · obtain ⟨b, hb, hba⟩ := h
      exact ih b hba hb
    exact ⟨a, ha, fun b hb => Nat.le_of_not_gt fun hba => h ⟨b, hb, hba⟩⟩

theorem exists_starts (hr : Function.Injective r) {A : Set B} (hA : A.Nonempty) :
    ∃ x, Starts r A x := by
  obtain ⟨x, hx, least⟩ := least_cost r (Q := fun x => x ∈ A) hA
  exact ⟨x, hx, fun y hy hne => Nat.lt_of_le_of_ne (least y hy) (fun e => hne (hr e.symm))⟩

namespace Heights

/-- A positive height is witnessed by a set we start and a second member of that
    set whose height is at most one below ours, or higher. -/
def Supported (F : I → Set B) (r h : B → ℕ) : Prop :=
  ∀ x, 0 < h x → ∃ i, Starts r (F i) x ∧ ∃ y ∈ F i, y ≠ x ∧ h x ≤ h y + 1

/-- A maximal assignment allows no strict pointwise improvement, even if we
    are free to choose a different feasible order. -/
def Maximal (P : B → Set B → Prop) (F : I → Set B) (h : B → ℕ) : Prop :=
  ∀ r g, Feasible P r → Supported F r g → (∀ x, h x ≤ g x) → ∀ x, g x ≤ h x

private theorem sum_le {f g : B → ℕ} (h : ∀ x, f x ≤ g x) (l : List B) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (h a) ih

private theorem sum_lt {f g : B → ℕ} (h : ∀ x, f x ≤ g x) {l : List B}
    {x : B} (hx : x ∈ l) (hlt : f x < g x) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with e | hx
    · subst a
      exact Nat.add_lt_add_of_lt_of_le hlt (sum_le h l)
    exact Nat.add_lt_add_of_le_of_lt (h a) (ih hx)

/-- Count the elements after x using an enumeration of B. -/
private def after (l : List B) (r : B → ℕ) (x : B) : ℕ :=
  (l.map fun y => if r x < r y then 1 else 0).sum

private theorem after_lt {l : List B} {x y : B} (hy : y ∈ l) (hxy : r x < r y) :
    after l r y < after l r x := by
  apply sum_lt _ hy
  · simp [hxy]
  · intro z
    by_cases h : r y < r z
    · simp [h, Nat.lt_trans hxy h]
    simp [h]

private theorem bounded {h : B → ℕ} (s : Supported F r h) {l : List B} (hl : ∀ x, x ∈ l)
    (x : B) : h x ≤ l.length := by
  have bound : h x ≤ after l r x := by
    induction x using (measure (after l r)).wf.induction with
    | h x ih =>
      by_cases pos : 0 < h x
      · obtain ⟨i, first, y, hy, ne, step⟩ := s x pos
        have lt := after_lt (hl y) (first.2 y hy ne)
        exact Nat.le_trans step (Nat.lt_of_le_of_lt (ih y lt) lt)
      exact Nat.le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)
  have size := sum_le (f := fun y => if r x < r y then 1 else 0)
    (g := Function.const B 1) (fun y => by by_cases h : r x < r y <;> simp [h]) l
  rw [List.map_const, List.sum_replicate_nat, Nat.mul_one] at size
  exact Nat.le_trans bound size

/-- Maximize the sum of the heights over all supported assignments and orders. -/
theorem exists_maximal [Finite B] (P : B → Set B → Prop) (F : I → Set B)
    (hp : ∃ r, Feasible P r) :
    ∃ r h, Feasible P r ∧ Supported F r h ∧ Maximal P F h := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let l := List.ofFn e.symm
  have hl (x : B) : x ∈ l := List.mem_ofFn.mpr ⟨e x, e.symm_apply_apply x⟩
  let Q := fun h => ∃ r, Feasible P r ∧ Supported F r h
  have hQ : ∃ h, Q h := by
    obtain ⟨r, hr⟩ := hp
    exact ⟨fun _ => 0, r, hr, fun _ pos => (Nat.lt_irrefl _ pos).elim⟩
  let cap := (l.map (Function.const B l.length)).sum
  obtain ⟨h, ⟨r, hr, hs⟩, hopt⟩ := least_cost (fun h => cap - (l.map h).sum) hQ
  refine ⟨r, h, hr, hs, ?_⟩
  intro r' g hr' hg hle x
  apply Nat.le_of_not_gt
  intro hlt
  have low := hopt g ⟨r', hr', hg⟩
  have high : (l.map g).sum ≤ cap := sum_le (bounded hg hl) l
  have better := sum_lt hle (hl x) hlt
  exact Nat.not_lt_of_ge low (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le better high) better)

/-- Increasing just one height can only help the witnesses of other elements.
    In a maximum assignment, the first element in any set must therefore be
    strictly higher than every other member of the set. -/
theorem Maximal.greatest {h : B → ℕ} (hm : Maximal P F h) (hr : Feasible P r)
    (s : Supported F r h) {i : I} {x : B} (hx : Starts r (F i) x) :
    ∀ y ∈ F i, y ≠ x → h y < h x := by
  classical
  intro y hy ne
  by_contra ht
  let g := fun z => if z = x then h z + 1 else h z
  have le (z : B) : h z ≤ g z := by
    by_cases hz : z = x <;> simp [g, hz]
  have sg : Supported F r g := by
    intro z pos
    by_cases hz : z = x
    · subst z
      refine ⟨i, hx, y, hy, ne, ?_⟩
      simpa [g, ne] using Nat.le_of_not_gt ht
    · have eq : g z = h z := by simp [g, hz]
      rw [eq] at pos
      obtain ⟨j, first, w, hw, hwz, step⟩ := s z pos
      refine ⟨j, first, w, hw, hwz, ?_⟩
      rw [eq]
      exact Nat.le_trans step (Nat.succ_le_succ (le w))
  have no := hm r g hr sg le x
  simp [g] at no
  exact Nat.not_succ_le_self _ no

end Heights

end Seese
