module

public import Seese.RankMinor
public import Seese.Matching
public import Seese.Activation
public import Mathlib.Data.Set.Card

/-! Section 6. Binary rank, well-linked sets and cuts of an induced graph. -/

@[expose] public section

namespace Seese

theorem AtLeast.exact {B : Type} {A : Set B} {n : ℕ} (h : AtLeast A n) :
    ∃ X ⊆ A, X.ncard = n ∧ AtLeast X n := by
  obtain ⟨f, hf, hA⟩ := h
  refine ⟨Set.range f, Set.range_subset_iff.mpr hA, ?_, f, hf, Set.mem_range_self⟩
  rw [Set.ncard_range_of_injective hf, Nat.card_fin]

namespace Binary

/-- Scalar product over the two-element field. The operation
    ¬ (p ↔ q) is addition modulo two. -/
def dot : ∀ {n : ℕ}, (Fin n → Prop) → (Fin n → Prop) → Prop
  | 0, _, _ => False
  | _ + 1, x, y => ¬ ((x 0 ∧ y 0) ↔ dot (x ∘ Fin.succ) (y ∘ Fin.succ))

variable {B : Type} (E : B → B → Prop)

/-- Factorization of the specified rectangle through n coordinates. -/
def Factors (X Y : Set B) (n : ℕ) : Prop :=
  ∃ (f g : B → Fin n → Prop), ∀ x ∈ X, ∀ y ∈ Y, E x y ↔ dot (f x) (g y)

theorem Factors.addRow {X Y : Set B} {n : ℕ} (h : Factors E X Y n) {a : B}
    (ha : a ∉ X) : Factors E (insert a X) Y (n + 1) := by
  classical
  obtain ⟨f,g,hfg⟩ := h
  let f' (x : B) : Fin n → Prop := if x = a then fun _ => False else f x
  refine ⟨fun x => Fin.cons (x = a) (f' x), fun y => Fin.cons (E a y) (g y), ?_⟩
  intro x hx y hy
  have zero {n : ℕ} (z : Fin n → Prop) : ¬ dot (fun _ => False) z := by
    induction n with
    | zero => simp [dot]
    | succ n ih =>
      simpa [dot, Function.comp_def] using ih (z ∘ Fin.succ)
  rcases hx with rfl | hx
  · simp [dot, f', Function.comp_def, zero]
  have ne : x ≠ a := fun e => ha (e ▸ hx)
  simpa [dot, ne, f', Function.comp_def] using hfg x hx y hy

variable [Finite B]

theorem factors_rows (X Y : Set B) : Factors E X Y X.ncard := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact ⟨fun _ _ => False, fun _ _ => False, fun _ hx => (Set.notMem_empty _ hx).elim⟩
  | @insert a X ha _ ih =>
    rw [Set.ncard_insert_of_notMem ha]
    exact Factors.addRow E ih ha

/-- Rank over the two-element field, defined by minimum inner dimension
    in a matrix factorization. -/
noncomputable def rank (X Y : Set B) : ℕ := by
  classical
  exact Nat.find (show ∃ n, Factors E X Y n from ⟨_, factors_rows E X Y⟩)

end Binary

namespace Graph

/-- The rank in any rectangle of the adjacency matrix. -/
noncomputable def rank (G : Graph) := Binary.rank G.E

def WellLinked (G : Graph) (W : Set G.B) : Prop :=
  ∀ U, min (W ∩ U).ncard (W \ U).ncard ≤ G.rank U (Set.univ \ U)

def Homogeneous (G : Graph) (W : Set G.B) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (G.E x y ↔ G.E u v)

/-- All cuts in the graph induced by D that separate X from Y have rank at least k. -/
def Linked (G : Graph) (X Y D : Set G.B) (k : ℕ) : Prop :=
  ∀ U ⊆ D, X ⊆ U → Disjoint U Y → k ≤ G.rank U (D \ U)

/-- The conclusions needed to build a matching on the chosen sides. -/
structure Bridge (G : Graph) (X Y V : Set G.B) : Prop where
  disjXY : Disjoint X Y
  disjXV : Disjoint X V
  disjYV : Disjoint Y V
  actX : ∃ r, (G.matrix X V).ActivationOrder r
  actY : ∃ r, (G.matrix Y V).ActivationOrder r
  distinctX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ V, ¬ (G.E x v ↔ G.E y v)
  distinctY : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∃ v ∈ V, ¬ (G.E x v ↔ G.E y v)
  minor : ∃ E : G.B → G.B → Prop, G.VertexMinor (X ∪ V ∪ Y) (X ∪ Y) E ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ Y, ¬ (E x v ↔ E y v)
  fullX : G.rank (X ∪ V) V = V.ncard
  fullY : G.rank (Y ∪ V) V = V.ncard

end Graph
end Seese
