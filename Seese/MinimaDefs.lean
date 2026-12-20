module

public import Seese.FeasibleOrders
public import Mathlib.Basic.Finite.Defs

/-! The two marks used to choose first members in Lemma 20. -/

@[expose] public section

namespace Seese

variable {B I : Type*} {r : B → ℕ} {P : B → Set B → Prop}
    {F : I → Set B} {M : Set B} {N : Set I}

/-- Element x comes first in A. -/
def Starts (r : B → ℕ) (A : Set B) (x : B) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → r x < r y

theorem Starts.unique {A : Set B} {x y : B} (hx : Starts r A x) (hy : Starts r A y) :
    x = y := by
  by_contra h
  exact Nat.lt_asymm (hx.2 y hy.1 (Ne.symm h)) (hy.2 x hx.1 h)

/-- We are about to take x, and S contains exactly the elements already taken. -/
def StartsNow (A : Set B) (x : B) (S : Set B) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ∉ S

theorem startsNow_iff (hr : Function.Injective r) {A : Set B} {x : B} :
    StartsNow A x {y | r y < r x} ↔ Starts r A x := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro y hy hne
    exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt (h.2 y hy)) (fun e => hne (hr e.symm))
  · intro h
    refine ⟨h.1, ?_⟩
    intro y hy
    change ¬ r y < r x
    by_cases hxy : y = x
    · subst y
      exact Nat.lt_irrefl _
    exact Nat.not_lt_of_ge (Nat.le_of_lt (h.2 y hy hxy))

/-- M marks elements and N marks indices. A marked element may start at most one
    marked set, and an unmarked element may start no marked set. -/
def markedRule (P : B → Set B → Prop) (F : I → Set B) (M : Set B) (N : Set I)
    (x : B) (S : Set B) : Prop :=
  P x S ∧ ∀ i ∈ N, StartsNow (F i) x S →
    x ∈ M ∧ ∀ j ∈ N, StartsNow (F j) x S → j = i

theorem markedRule_increasing (hP : Increasing P) (F : I → Set B) (M : Set B) (N : Set I) :
    Increasing (markedRule P F M N) := by
  intro x S T hST hx h
  have earlier {i : I} (hi : StartsNow (F i) x T) : StartsNow (F i) x S :=
    ⟨hi.1, fun y hy hyS => hi.2 y hy (hST hyS)⟩
  refine ⟨hP hST hx h.1, ?_⟩
  intro i hi hxi
  obtain ⟨hm, hu⟩ := h.2 i hi (earlier hxi)
  exact ⟨hm, fun j hj hxj => hu j hj (earlier hxj)⟩

theorem feasible_of_marked (h : Feasible (markedRule P F M N) r) : Feasible P r :=
  ⟨h.1, fun x => (h.2 x).1⟩

end Seese
