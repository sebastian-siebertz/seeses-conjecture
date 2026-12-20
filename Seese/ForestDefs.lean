module

public import Seese.Graph

/-! Common data for ordering the third set and extracting paths. -/

@[expose] public section

namespace Seese

variable {B κ L : Type} {k : ℕ}

/-- Strict total order on S. Its behavior outside S is immaterial. -/
structure StrictOn (S : Set B) (R : B → B → Prop) : Prop where
  irrefl : ∀ ⦃x⦄, x ∈ S → ¬ R x x
  trans : ∀ ⦃x y z⦄, x ∈ S → y ∈ S → z ∈ S → R x y → R y z → R x z
  total : ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → R x y ∨ R y x

/-- The order on the rows witnesses acyclicity. Only the colors and lists are given
    to the formulas. -/
structure GoodLists (D S : Set B) (d : B → κ × List B) : Prop where
  inj : Set.InjOn d D
  entries : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ (d x).2 → y ∈ D ∪ S
  acyclic : ∃ r : B → ℕ, ∀ ⦃x y⦄, x ∈ D → y ∈ D → y ∈ (d x).2 → r y < r x

structure ListFormulas (L κ : Type) (k : ℕ) where
  color : κ → GraphFormula L
  entry : Fin k → GraphFormula L

def ListFormulas.Gives (φ : ListFormulas L κ k) (G : Graph) (s : L → Set G.B)
    (V : Set G.B) (d : G.B → κ × List G.B) : Prop :=
  ∀ x ∈ V, (d x).2.length ≤ k ∧
    (∀ i, GraphFormula.eval (φ.color i) G s x x ↔ (d x).1 = i) ∧
    (∀ (i : Fin k) y, GraphFormula.eval (φ.entry i) G s x y ↔
      (d x).2[i.val]? = some y)

def ListArc (V : Set B) (dX dY : B → κ × List B) (x y : B) : Prop :=
  x ∈ V ∧ (y ∈ (dX x).2 ∨ y ∈ (dY x).2)

/-- The auxiliary graph J, with any unused vertices left isolated. -/
def ListGraph (V : Set B) (dX dY : B → κ × List B) (x y : B) : Prop :=
  ListArc V dX dY x y ∨ ListArc V dX dY y x

/-- A separator with at most h vertices, and the side A containing the remaining X.
    Endpoints are allowed in the separator. -/
def Separated (X Y : Set B) (J : B → B → Prop) (h : ℕ) : Prop :=
  ∃ S A : Set B, (∃ f : S → Fin h, Function.Injective f) ∧ X \ S ⊆ A ∧
    (∀ y ∈ Y \ S, y ∉ A) ∧ ∀ x y, x ∉ S → y ∉ S → J x y → (x ∈ A ↔ y ∈ A)

end Seese
