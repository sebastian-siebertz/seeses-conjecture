module

public import Seese.Graph

/-! The construction-tree definition in Section 3.2. The vertices are named
    by the final graph throughout. A label outside the current domain is ignored. -/

@[expose] public section

namespace Seese

inductive Expression {B : Type} (k : ℕ) :
    Set B → (B → Fin k) → (B → B → Prop) → Prop where
  | leaf (x : B) (c : Fin k) : Expression k {x} (fun _ => c) (fun _ _ => False)
  | union {S T : Set B} {f g : B → Fin k} {R U : B → B → Prop} :
      Disjoint S T → Expression k S f R → Expression k T g U →
      ∀ h : B → Fin k, (∀ x ∈ S, h x = f x) → (∀ x ∈ T, h x = g x) →
        Expression k (S ∪ T) h (fun x y => R x y ∨ U x y)
  | relabel {S : Set B} {f : B → Fin k} {R : B → B → Prop} :
      Expression k S f R → ∀ i j : Fin k,
        Expression k S (fun x => if f x = i then j else f x) R
  | join {S : Set B} {f : B → Fin k} {R : B → B → Prop} :
      Expression k S f R → ∀ i j : Fin k, i ≠ j →
        Expression k S f (fun x y => R x y ∨ (x ∈ S ∧ y ∈ S ∧
          ((f x = i ∧ f y = j) ∨ (f x = j ∧ f y = i))))

def Graph.WidthLE (G : Graph) (k : ℕ) : Prop :=
  IsEmpty G.B ∨ ∃ f, Expression k Set.univ f G.E

def UnboundedCliqueWidth (C : Set Graph) : Prop :=
  ¬ ∃ k : ℕ, ∀ G ∈ C, G.WidthLE k

/-- Theorem 1 in the induced-output formulation. -/
def Theorem1 : Prop :=
  ∀ C : Set Graph, UnboundedCliqueWidth C → GraphUniversal C

end Seese
