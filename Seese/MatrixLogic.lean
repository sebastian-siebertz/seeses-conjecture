module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Basic

/-! The language of the finite matrices in Theorem 13. -/

@[expose] public section

namespace Seese

/-- Every column is also a row. The additional rows are the complement of V. -/
structure RowMatrix where
  B : Type
  finiteRows : Finite B
  V : Set B
  E : B → B → Prop
  entry_col : ∀ y v, E y v → v ∈ V

/-- A first-order formula with k extra unary predicates and n free variable slots.
    Quantifiers bind individual rows. There is no symbol for an activation order. -/
inductive FO (k : ℕ) : ℕ → Type where
  | equal {n} : Fin n → Fin n → FO k n
  | column {n} : Fin n → FO k n
  | entry {n} : Fin n → Fin n → FO k n
  | marked {n} : Fin k → Fin n → FO k n
  | neg {n} : FO k n → FO k n
  | conj {n} : FO k n → FO k n → FO k n
  | ex {n} : FO k (n + 1) → FO k n

def prepend {B : Type} {n : ℕ} (x : B) (xs : Fin n → B) : Fin (n + 1) → B :=
  Fin.cases (motive := fun _ => B) x xs

def FO.holds {k : ℕ} (M : RowMatrix) (marks : Fin k → Set M.B) :
    {n : ℕ} → FO k n → (Fin n → M.B) → Prop
  | _, .equal i j, v => v i = v j
  | _, .column i, v => v i ∈ M.V
  | _, .entry i j, v => M.E (v i) (v j)
  | _, .marked c i, v => v i ∈ marks c
  | _, .neg φ, v => ¬ FO.holds M marks φ v
  | _, .conj φ ψ, v => FO.holds M marks φ v ∧ FO.holds M marks ψ v
  | _, .ex φ, v => ∃ x, FO.holds M marks φ (prepend x v)

/-- The image of f can be selected by one additional unary mark.
    Only the entries on this output domain have to agree with the given graph. -/
def Universal {k : ℕ} (C : Set RowMatrix) (φ : FO k 2) : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Prop),
    (∀ i, ¬ G i i) → (∀ i j, G i j → G j i) →
    ∃ M ∈ C, ∃ (marks : Fin k → Set M.B) (f : Fin n → M.B),
      Function.Injective f ∧ ∀ i j, G i j ↔
        FO.holds M marks φ (prepend (f i) (prepend (f j) Fin.elim0))

def MonadicallyDependent (C : Set RowMatrix) : Prop :=
  ¬ ∃ (k : ℕ) (φ : FO k 2), Universal C φ

/-- A test has one distinguished point in slot zero, followed by its parameters. -/
def FO.test {n : ℕ} (φ : FO 0 (n + 1)) (M : RowMatrix)
    (u : Fin n → M.B) (z : M.B) : Prop :=
  FO.holds M Fin.elim0 φ (prepend z u)

end Seese
