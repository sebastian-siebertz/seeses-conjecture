module

public import Seese.MatrixLogic

/-! MSO on matrices. The two types of variable names stand for rows and sets of rows.
    A binder adds the name 'none'. Renaming is an explicit syntactic operation.
    All formulas are finite trees, with no atom for comparing positions in an order. -/

@[expose] public section

namespace Seese

inductive MSO : Type → Type → Type 1 where
  | eq {V S} : V → V → MSO V S
  | col {V S} : V → MSO V S
  | entry {V S} : V → V → MSO V S
  | mem {V S} : V → S → MSO V S
  | neg {V S} : MSO V S → MSO V S
  | conj {V S} : MSO V S → MSO V S → MSO V S
  | ex {V S} : MSO (Option V) S → MSO V S
  | exSet {V S} : MSO V (Option S) → MSO V S
  | rename {V S W T} : MSO V S → (V → W) → (S → T) → MSO W T
  | fo {V S} {k n : ℕ} : FO k n → (Fin n → V) → (Fin k → S) → MSO V S

/-- Extend an assignment by one bound variable. -/
def bindOne {U A : Type} (x : A) (s : U → A) : Option U → A
  | none => x
  | some i => s i

namespace MSO

def holds {V S} (φ : MSO V S) (M : RowMatrix)
    (v : V → M.B) (s : S → Set M.B) : Prop :=
  match φ with
  | .eq x y => v x = v y
  | .col x => v x ∈ M.V
  | .entry x y => M.E (v x) (v y)
  | .mem x c => v x ∈ s c
  | .neg ψ => ¬ ψ.holds M v s
  | .conj ψ θ => ψ.holds M v s ∧ θ.holds M v s
  | .ex ψ => ∃ x, ψ.holds M (bindOne x v) s
  | .exSet ψ => ∃ U, ψ.holds M v (bindOne U s)
  | .rename ψ f g => ψ.holds M (v ∘ f) (s ∘ g)
  | .fo ψ f g => FO.holds M (s ∘ g) ψ (v ∘ f)

variable {V S : Type}

def imp (p q : MSO V S) : MSO V S := .neg (.conj p (.neg q))
def all (p : MSO (Option V) S) : MSO V S := .neg (.ex (.neg p))
def allSet (p : MSO V (Option S)) : MSO V S := .neg (.exSet (.neg p))

@[simp] theorem imp_holds (p q : MSO V S) (M : RowMatrix) (v s) :
    (imp p q).holds M v s ↔ (p.holds M v s → q.holds M v s) := by
  simp [imp, holds]

@[simp] theorem all_holds (p : MSO (Option V) S) (M : RowMatrix) (v s) :
    (all p).holds M v s ↔ ∀ x, p.holds M (bindOne x v) s := by
  simp [all, holds]

@[simp] theorem allSet_holds (p : MSO V (Option S)) (M : RowMatrix) (v s) :
    (allSet p).holds M v s ↔ ∀ A, p.holds M v (bindOne A s) := by
  simp [allSet, holds]

end MSO
end Seese
