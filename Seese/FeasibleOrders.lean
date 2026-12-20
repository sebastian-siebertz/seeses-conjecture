module

public import Mathlib.Data.Set.Basic

/-! Section 7. Feasible orders for the proof of Theorem 13. -/
@[expose] public section

namespace Seese

variable {B : Type*}

/-- Reading more rows preserves the availability of an unread row. -/
def Increasing (P : B → Set B → Prop) : Prop :=
  ∀ ⦃b : B⦄ ⦃S T : Set B⦄, S ⊆ T → b ∉ T → P b S → P b T

/-- A strict order given by distinct natural positions. Only comparisons matter. -/
def Feasible (P : B → Set B → Prop) (r : B → ℕ) : Prop :=
  Function.Injective r ∧ ∀ x, P x {y | r y < r x}

/-- Require row a to have been read before we take row b. -/
def requireBefore (P : B → Set B → Prop) (a b x : B) (S : Set B) : Prop :=
  P x S ∧ (x = b → a ∈ S)

theorem requireBefore_increasing {P : B → Set B → Prop}
    (hP : Increasing P) (a b : B) : Increasing (requireBefore P a b) := by
  intro x S T hST hx h
  exact ⟨hP hST hx h.1, fun heq => hST (h.2 heq)⟩

end Seese
