module

public import Seese.RankBasic

/-! Elementary operations over the two-element field. We use row elimination
    to bound the sum of two ranks in a common coordinate space. -/

@[expose] public section

namespace Seese.Binary

abbrev Vec (n : ℕ) := Fin n → Prop

def glue {m : ℕ} (x : Vec m) : ∀ {n : ℕ}, Vec n → Vec (m+n)
  | 0, _ => x
  | _ + 1, u => Fin.cons (u 0) (glue x (u ∘ Fin.succ))

theorem dot_glue {m n : ℕ} (x y : Vec m) (u v : Vec n) :
    dot (glue x u) (glue y v) ↔ ¬ (dot x y ↔ dot u v) := by
  induction n with
  | zero => simp [dot,glue]
  | succ n ih =>
    rw [glue,glue,dot]
    simp only [Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    have eq := ih (u ∘ Fin.succ) (v ∘ Fin.succ)
    simp only [Function.comp_def] at eq
    rw [eq]
    rw [dot.eq_2 _ u v]
    simp only [Function.comp_def]
    grind

theorem dot_zero {n : ℕ} (z : Vec n) : ¬ dot (fun _ => False) z := by
  induction n with
  | zero => simp [dot]
  | succ n ih => simpa [dot, Function.comp_def] using ih (z ∘ Fin.succ)

theorem dot_zero_right {n : ℕ} (z : Vec n) : ¬ dot z (fun _ => False) :=
  fun h => dot_zero z ((dot_swap _ _).mp h)

def add {n : ℕ} (x y : Vec n) : Vec n := fun i => ¬ (x i ↔ y i)

theorem dot_add {n : ℕ} (x y z : Vec n) :
    dot (add x y) z ↔ ¬ (dot x z ↔ dot y z) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    have eq := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (z ∘ Fin.succ)
    rw [dot,dot.eq_2 _ x z,dot.eq_2 _ y z]
    change (¬ (((¬ (x 0 ↔ y 0)) ∧ z 0) ↔ dot (add (x ∘ Fin.succ) (y ∘ Fin.succ))
      (z ∘ Fin.succ))) ↔ _
    rw [eq]
    grind

/-- Eliminate the first coordinate in x by adding p when needed. -/
noncomputable def eliminate {n : ℕ} (p x : Vec (n+1)) : Vec n := by
  classical
  exact if x 0 then add (x ∘ Fin.succ) (p ∘ Fin.succ) else x ∘ Fin.succ

theorem dot_pivot {n : ℕ} {p : Vec (n+1)} (hp : p 0) (x y : Vec (n+1)) :
    dot x y ↔ ¬ ((x 0 ∧ dot p y) ↔ dot (eliminate p x) (y ∘ Fin.succ)) := by
  by_cases hx : x 0
  · simp only [eliminate, hx, ↓reduceIte,dot_add]
    rw [dot.eq_2 _ x y, dot.eq_2 _ p y]
    grind
  simp [dot,eliminate,hx]

variable {B : Type} [Finite B] {E F : B → B → Prop} {X Y : Set B}

theorem rank_congr_le (h : ∀ x ∈ X, ∀ y ∈ Y, E x y ↔ F x y) :
    rank E X Y ≤ rank F X Y := by
  obtain ⟨f,g,hfg⟩ := factors_rank F X Y
  exact rank_le _ _ _ ⟨f,g,fun x hx y hy => (h x hx y hy).trans (hfg x hx y hy)⟩

theorem rank_congr (h : ∀ x ∈ X, ∀ y ∈ Y, E x y ↔ F x y) :
    rank E X Y = rank F X Y :=
  le_antisymm (rank_congr_le h) (rank_congr_le fun x hx y hy => (h x hx y hy).symm)

theorem rank_plus_one (u v : B → Prop)
    (h : ∀ x ∈ X, ∀ y ∈ Y, E x y ↔ ¬ ((u x ∧ v y) ↔ F x y)) :
    rank E X Y ≤ rank F X Y + 1 := by
  obtain ⟨f,g,hfg⟩ := factors_rank F X Y
  apply rank_le
  refine ⟨fun x => Fin.cons (u x) (f x), fun y => Fin.cons (v y) (g y), ?_⟩
  intro x hx y hy
  simpa only [dot,Fin.cons_zero,Function.comp_def,Fin.cons_succ,hfg x hx y hy] using h x hx y hy

theorem rank_zero (h : ∀ x ∈ X, ∀ y ∈ Y, ¬ E x y) : rank E X Y = 0 := by
  refine Nat.eq_zero_of_le_zero (rank_le _ _ _ ⟨fun _ _ => False, fun _ _ => False, ?_⟩)
  intro x hx y hy
  simp [h x hx y hy,dot]

end Seese.Binary
