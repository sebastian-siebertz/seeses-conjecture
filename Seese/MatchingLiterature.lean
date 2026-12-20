module

public import Seese.Matching

/-! Classical inputs to Section 4. We deduce the two-sided Ramsey statement
from the ordinary finite theorem inside the project. -/

public section

namespace Seese.Literature

/-- Finite Ramsey theorem, in the increasing enumeration of subsets.
Only colors on strictly increasing lists are used. -/
structure Ramsey : Prop where
  apply (D : Type) [Finite D] [Nonempty D] (n s : ℕ) :
    ∃ N : ℕ, ∀ color : (Fin n → Fin N) → D,
      ∃ (u : Fin s → Fin N) (d : D), StrictMono u ∧
        ∀ e : Fin n → Fin s, StrictMono e → color (u ∘ e) = d

/-- Erdős and Szekeres. In a list of n² distinct entries one can find a
monotone subsequence of length n. -/
structure ErdosSzekeres : Prop where
  apply {n m : ℕ} (f : Fin (n*n) → Fin m) (hf : Function.Injective f) :
    ∃ e : Fin n → Fin (n*n), StrictMono e ∧ (StrictMono (f ∘ e) ∨ StrictAnti (f ∘ e))

/-- Ding, Oporowski, Oxley and Vertigan, Corollary 2.4.
Use a bipartite graph with neighborhoods distinct on the row side. -/
structure Ding : Prop where
  apply (h : ℕ) :
    ∃ s : ℕ, ∀ {B : Type} [Finite B] (A : B → B → Prop) (X Y : Set B),
      Disjoint X Y → AtLeast X s →
      (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → ∃ y ∈ Y, ¬ (A x y ↔ A x' y)) →
      ∃ u v : Fin h → B, Function.Injective u ∧ Function.Injective v ∧
        (∀ i, u i ∈ X) ∧ (∀ i, v i ∈ Y) ∧
        ((∀ i j, A (u i) (v j) ↔ i = j) ∨ (∀ i j, A (u i) (v j) ↔ i ≠ j) ∨
          (∀ i j, A (u i) (v j) ↔ i ≤ j))

end Seese.Literature
