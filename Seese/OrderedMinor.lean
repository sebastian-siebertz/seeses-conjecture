module

public import Seese.RankMinor
public import Seese.ForestDefs

@[expose] public section

namespace Seese

/-- On an ordered induced subgraph, a fixed MSO formula can produce
every vertex-minor on its specified vertices. -/
def OrderedMinor : Prop :=
  ∀ {L : Type} [Finite L] (φ : GraphFormula L),
    ∃ T : Type, ∃ _ : Finite T, ∃ ψ : GraphFormula T,
      ∀ (G : Graph) (D B : Set G.B) (E : G.B → G.B → Prop) (s : L → Set G.B),
      StrictOn D (GraphFormula.eval φ G s) → G.VertexMinor D B E →
      ∃ t, ∀ x ∈ B, ∀ y ∈ B, GraphFormula.eval ψ G t x y ↔ E x y

end Seese
