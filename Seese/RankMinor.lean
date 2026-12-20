module

public import Seese.Graph

/-! Local complementation and vertex-minors on specified vertices. -/

@[expose] public section

namespace Seese.Graph

/-- Complement edges between the distinct neighbors of v. -/
def complementAt {B : Type} (R : B → B → Prop) (v x y : B) : Prop :=
  ¬ (R x y ↔ (x ≠ y ∧ R v x ∧ R v y))

/-- Only vertices in D may be used for local complementation. Values outside
    D do not matter, since the final graph will be restricted to a subset of D. -/
inductive LocallyEquivalent (G : Graph) (D : Set G.B) : (G.B → G.B → Prop) → Prop
  | start : LocallyEquivalent G D G.E
  | step {R : G.B → G.B → Prop} (prev : LocallyEquivalent G D R) {v : G.B}
      (hv : v ∈ D) : LocallyEquivalent G D (complementAt R v)

/-- A vertex-minor of the graph induced by D, on the very vertices in B. -/
def VertexMinor (G : Graph) (D B : Set G.B) (E : G.B → G.B → Prop) : Prop :=
  B ⊆ D ∧ ∃ R, G.LocallyEquivalent D R ∧ ∀ x ∈ B, ∀ y ∈ B, E x y ↔ R x y

end Seese.Graph
