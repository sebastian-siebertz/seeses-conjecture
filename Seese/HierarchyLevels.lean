module

public import Seese.CliqueWidth
public import Mathlib.Data.Set.Card

/-! The classes in Section 10.2. The representations are on the original
vertex set, so membership is independent of the names of the vertices. -/

@[expose] public section

namespace Seese.Hierarchy

def BoundedOrder (C : Set Graph) : Prop :=
  ∃ n : ℕ, ∀ G ∈ C, Nat.card G.B ≤ n

def ArbitrarilyLarge (C : Set Graph) : Prop :=
  ∀ n : ℕ, ∃ G ∈ C, n < Nat.card G.B

theorem large_iff {C : Set Graph} : ArbitrarilyLarge C ↔ ¬ BoundedOrder C := by
  constructor
  · rintro h ⟨n, hn⟩
    obtain ⟨G, hG, large⟩ := h n
    exact (Nat.not_lt_of_le (hn G hG)) large
  · intro h n
    by_contra hn
    exact h ⟨n, fun G hG => Nat.le_of_not_lt fun large => hn ⟨G, hG, large⟩⟩

def paths : Set Graph :=
  {G | ∃ n : ℕ, ∃ f : G.B ≃ Fin (n+1), ∀ x y, G.E x y ↔
    (f x).val + 1 = (f y).val ∨ (f y).val + 1 = (f x).val}

/-- Each nonroot vertex has one parent, exactly one level nearer the root.
The underlying graph has precisely the edges to those parents. -/
def Rooted (G : Graph) (depth : G.B → ℕ) : Prop :=
  ∃ (r : G.B) (p : G.B → G.B), depth r = 0 ∧
    (∀ v, v ≠ r → depth v = depth (p v) + 1) ∧
    ∀ x y, G.E x y ↔ (x ≠ r ∧ p x = y) ∨ (y ≠ r ∧ p y = x)

def trees : Set Graph := {G | ∃ depth, Rooted G depth}

def heightAtMost (h : ℕ) : Set Graph :=
  {G | ∃ depth, Rooted G depth ∧ ∀ x, depth x ≤ h}

/-- The first index represents height one. Height zero belongs to the
separate classification of bounded classes. -/
inductive Level where
  | height (n : ℕ)
  | paths
  | trees
  | graphs
  deriving DecidableEq

def Level.rep : Level → Set Graph
  | .height n => heightAtMost (n+1)
  | .paths => Hierarchy.paths
  | .trees => Hierarchy.trees
  | .graphs => Set.univ

def Level.before : Level → Level → Prop
  | .height n, .height m => n < m
  | .height _, _ => True
  | .paths, .trees | .paths, .graphs | .trees, .graphs => True
  | _, _ => False

theorem Level.trichotomy (i j : Level) : i.before j ∨ i = j ∨ j.before i := by
  cases i <;> cases j <;> simp [Level.before]
  omega

/-- All edge and label operations are as in Expression. At a union one
of the two current domains must be a singleton. -/
inductive LinearExpression {B : Type} (k : ℕ) :
    Set B → (B → Fin k) → (B → B → Prop) → Prop where
  | leaf (x : B) (c : Fin k) : LinearExpression k {x} (fun _ => c) (fun _ _ => False)
  | union {S T : Set B} {f g : B → Fin k} {R U : B → B → Prop} :
      Disjoint S T → ((∃ x, S = {x}) ∨ (∃ x, T = {x})) →
      LinearExpression k S f R → LinearExpression k T g U →
      ∀ h : B → Fin k, (∀ x ∈ S, h x = f x) → (∀ x ∈ T, h x = g x) →
        LinearExpression k (S ∪ T) h (fun x y => R x y ∨ U x y)
  | relabel {S : Set B} {f : B → Fin k} {R : B → B → Prop} :
      LinearExpression k S f R → ∀ i j : Fin k,
        LinearExpression k S (fun x => if f x = i then j else f x) R
  | join {S : Set B} {f : B → Fin k} {R : B → B → Prop} :
      LinearExpression k S f R → ∀ i j : Fin k, i ≠ j →
        LinearExpression k S f (fun x y => R x y ∨ (x ∈ S ∧ y ∈ S ∧
          ((f x = i ∧ f y = j) ∨ (f x = j ∧ f y = i))))

def LinearWidthLE (G : Graph) (k : ℕ) : Prop :=
  IsEmpty G.B ∨ ∃ f, LinearExpression k Set.univ f G.E

def UnboundedLinearWidth (C : Set Graph) : Prop :=
  ¬ ∃ k : ℕ, ∀ G ∈ C, LinearWidthLE G k

theorem width_of_linear {G : Graph} {k : ℕ} (h : LinearWidthLE G k) : G.WidthLE k := by
  rcases h with empty | ⟨f, expr⟩
  · exact Or.inl empty
  refine Or.inr ⟨f, ?_⟩
  suffices ∀ {S : Set G.B} {g E}, LinearExpression k S g E → Expression k S g E from
    this expr
  intro S g E h
  induction h with
  | leaf x c => exact .leaf x c
  | union dis _ _ _ l hl hr a b => exact .union dis a b l hl hr
  | relabel _ i j ih => exact .relabel ih i j
  | join _ i j ne ih => exact .join ih i j ne

end Seese.Hierarchy
