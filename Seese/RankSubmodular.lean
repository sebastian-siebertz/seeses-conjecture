module

public import Seese.RankVectors

/-! Oum, Proposition 4.1. We prove the rectangular submodular
    inequality over the two-element field. -/

@[expose] public section

namespace Seese.Binary

variable {B : Type} [Finite B] {A P C Q : Set B}

/-- Two rectangles factor through the same coordinate space. If the rows
    of the first factor are orthogonal to the columns of the second, their
    ranks add up to at most the dimension of that space. -/
theorem orthogonal {n : ℕ} (f g h k : B → Vec n)
    (orth : ∀ x ∈ A, ∀ y ∈ Q, ¬ dot (f x) (k y)) :
    rank (fun x y => dot (f x) (g y)) A P +
      rank (fun x y => dot (h x) (k y)) C Q ≤ n := by
  induction n with
  | zero =>
    have zero1 := rank_zero (X := A) (Y := P) (E := fun x y => dot (f x) (g y))
      (by intros; simp [dot])
    have zero2 := rank_zero (X := C) (Y := Q) (E := fun x y => dot (h x) (k y))
      (by intros; simp [dot])
    rw [zero1,zero2]
  | succ n ih =>
    let g' := fun y => g y ∘ Fin.succ
    let k' := fun y => k y ∘ Fin.succ
    by_cases found : ∃ a ∈ A, f a 0
    · obtain ⟨a,ha,hp⟩ := found
      -- Pivot on row a. The second rectangle is unchanged.
      let f' := fun x => eliminate (f a) (f x)
      let h' := fun x => eliminate (f a) (h x)
      have same (z : Vec (n+1)) (y) (hy : y ∈ Q) :
          dot z (k y) ↔ dot (eliminate (f a) z) (k' y) := by
        rw [dot_pivot hp z (k y)]
        simp only [orth a ha y hy, and_false, false_iff, not_not, k']
      have orth' : ∀ x ∈ A, ∀ y ∈ Q, ¬ dot (f' x) (k' y) :=
        fun x hx y hy d => orth x hx y hy ((same (f x) y hy).mpr d)
      have bound := ih f' g' h' k' orth'
      have lt : rank (fun x y => dot (f x) (g y)) A P ≤
          rank (fun x y => dot (f' x) (g' y)) A P + 1 :=
        rank_plus_one (fun x => f x 0) (fun y => dot (f a) (g y))
          (fun x _ y _ => dot_pivot hp (f x) (g y))
      have eq : rank (fun x y => dot (h x) (k y)) C Q =
          rank (fun x y => dot (h' x) (k' y)) C Q :=
        rank_congr fun x _ y hy => same (h x) y hy
      omega
    · -- If no pivot is available, the first rectangle is unchanged.
      let f' := fun x => f x ∘ Fin.succ
      let h' := fun x => h x ∘ Fin.succ
      have same (x) (hx : x ∈ A) (z : Vec (n+1)) :
          dot (f x) z ↔ dot (f' x) (z ∘ Fin.succ) := by
        have no : ¬ f x 0 := fun yes => found ⟨x,hx,yes⟩
        simp [dot,no,f']
      have orth' : ∀ x ∈ A, ∀ y ∈ Q, ¬ dot (f' x) (k' y) :=
        fun x hx y hy d => orth x hx y hy ((same x hx (k y)).mpr d)
      have bound := ih f' g' h' k' orth'
      have eq : rank (fun x y => dot (f x) (g y)) A P =
          rank (fun x y => dot (f' x) (g' y)) A P :=
        rank_congr fun x hx y _ => same x hx (g y)
      have lt : rank (fun x y => dot (h x) (k y)) C Q ≤
          rank (fun x y => dot (h' x) (k' y)) C Q + 1 :=
        rank_plus_one (fun x => h x 0) (fun y => k y 0)
          (fun x _ y _ => by rw [dot])
      omega

/-- Combine two minimum factorizations by concatenating their coordinates.
    On a common row and column the two identical entries add to zero. -/
theorem submodular (E : B → B → Prop) (A P C Q : Set B) :
    rank E (A ∪ C) (P ∩ Q) + rank E (A ∩ C) (P ∪ Q) ≤ rank E A P + rank E C Q := by
  classical
  obtain ⟨f,g,fg⟩ := factors_rank E A P
  obtain ⟨h,k,hk⟩ := factors_rank E C Q
  let f' (x : B) := glue (f x) (h x)
  let k' (y : B) := glue (g y) (k y)
  let g' (y : B) := if y ∈ P then glue (g y) (fun _ : Fin (rank E C Q) => False)
                    else glue (fun _ : Fin (rank E A P) => False) (k y)
  let h' (x : B) := if x ∈ A then glue (f x) (fun _ : Fin (rank E C Q) => False)
                    else glue (fun _ : Fin (rank E A P) => False) (h x)
  have orth : ∀ x ∈ A ∩ C, ∀ y ∈ P ∩ Q, ¬ dot (f' x) (k' y) := by
    intro x hx y hy d
    exact (dot_glue _ _ _ _).mp d ((fg x hx.1 y hy.1).symm.trans (hk x hx.2 y hy.2))
  have eq1 : rank E (A ∩ C) (P ∪ Q) =
      rank (fun x y => dot (f' x) (g' y)) (A ∩ C) (P ∪ Q) := by
    apply rank_congr
    intro x hx y hy
    by_cases inside : y ∈ P
    · simpa [f',g',inside,dot_glue,dot_zero_right] using fg x hx.1 y inside
    simpa [f',g',inside,dot_glue,dot_zero_right] using hk x hx.2 y (hy.resolve_left inside)
  have eq2 : rank E (A ∪ C) (P ∩ Q) =
      rank (fun x y => dot (h' x) (k' y)) (A ∪ C) (P ∩ Q) := by
    apply rank_congr
    intro x hx y hy
    by_cases inside : x ∈ A
    · simpa [h',k',inside,dot_glue,dot_zero] using fg x inside y hy.1
    simpa [h',k',inside,dot_glue,dot_zero] using hk x (hx.resolve_left inside) y hy.2
  rw [eq1,eq2, Nat.add_comm]
  exact orthogonal f' g' h' k' orth

end Seese.Binary
