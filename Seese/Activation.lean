module

public import Seese.MSO
public import Seese.FeasibleOrders

/-! The precise target for Theorem 13 of seese-finite.tex. -/

@[expose] public section

namespace Seese

namespace RowMatrix

/-- All rows outside the column set come first. When we read a column's row,
    the rows already seen must distinguish it from every other column. -/
def rule (M : RowMatrix) (v : M.B) (A : Set M.B) : Prop :=
  v ∈ M.V → (∀ x, x ∉ M.V → x ∈ A) ∧
    ∀ w ∈ M.V, w ≠ v → ∃ y ∈ A, ¬ (M.E y v ↔ M.E y w)

def ActivationOrder (M : RowMatrix) (r : M.B → ℕ) : Prop :=
  Feasible M.rule r

theorem rule_increasing (M : RowMatrix) : Increasing M.rule := by
  intro v A A' h _ hp hv
  obtain ⟨hx, hd⟩ := hp hv
  refine ⟨fun x h' => h (hx x h'), ?_⟩
  intro w hw hne
  obtain ⟨y, hy, diff⟩ := hd w hw hne
  exact ⟨y, h hy, diff⟩

/-- There is a distinguishing row strictly before both targets. -/
theorem ActivationOrder.separates {M : RowMatrix} {r : M.B → ℕ}
    (h : M.ActivationOrder r) {a b : M.B} (ha : a ∈ M.V) (hb : b ∈ M.V) (hne : a ≠ b) :
    ∃ t, r t < r a ∧ r t < r b ∧ ¬ (M.E t a ↔ M.E t b) := by
  rcases Nat.le_total (r a) (r b) with hab | hba
  · obtain ⟨t, ht, hd⟩ := (h.2 a ha).2 b hb hne.symm
    exact ⟨t, ht, Nat.lt_of_lt_of_le ht hab, hd⟩
  · obtain ⟨t, ht, hd⟩ := (h.2 b hb).2 a ha hne
    exact ⟨t, Nat.lt_of_lt_of_le ht hba, ht, fun e => hd e.symm⟩

end RowMatrix

/-- A fixed palette, a fixed number of positions and a fixed set of unary marks.
    The two free vertex variables of an entry formula are the column and the row.
    The witnessing order is never available to a formula. -/
structure Scheme (L C : Type) (k : ℕ) where
  color : C → MSO Unit L
  entry : Fin k → MSO Bool L

/-- The semantics of the unary color predicates and binary tuple predicates.
    A description is literally a color and a list, without any padding. -/
def Scheme.Realizes {L C : Type} {k : ℕ} (σ : Scheme L C k)
    (M : RowMatrix) (marks : L → Set M.B) (d : M.V → C × List M.B) : Prop :=
  ∀ v : M.V, (d v).2.length ≤ k ∧
    (∀ c, (σ.color c).holds M (fun _ => v.val) marks ↔ (d v).1 = c) ∧
    (∀ (i : Fin k) (y : M.B), (σ.entry i).holds M (fun b => if b then y else v.val) marks ↔
      (d v).2[i.val]? = some y)

/-- One choice of marks and one order must work simultaneously for all the columns. -/
def Scheme.Works {L C : Type} {k : ℕ} (σ : Scheme L C k) (M : RowMatrix) : Prop :=
  ∃ (marks : L → Set M.B) (d : M.V → C × List M.B) (r : M.B → ℕ),
    σ.Realizes M marks d ∧ Function.Injective d ∧ M.ActivationOrder r ∧
      ∀ v : M.V, ∀ y ∈ (d v).2, r y < r v.val

/-- The same formulas and bounds work throughout the family. -/
def UniformDescriptions (𝓜 : Set RowMatrix) : Prop :=
  ∃ (L C : Type) (_ : Finite L) (_ : Finite C) (k : ℕ) (σ : Scheme L C k),
    ∀ M ∈ 𝓜, σ.Works M

/-- Statement of Theorem 13. This definition records the proof obligation. -/
def Theorem13 : Prop :=
  ∀ 𝓜 : Set RowMatrix, MonadicallyDependent 𝓜 →
    (∀ M ∈ 𝓜, ∃ r, M.ActivationOrder r) → UniformDescriptions 𝓜

end Seese
