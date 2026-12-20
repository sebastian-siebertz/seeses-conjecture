module

public import Seese.Dependence
public import Seese.Hierarchy

/-! The proof of Corollary 25 following the paper. An alternative proof
using the trace bound is in Seese.Dependence. -/

@[expose] public section

namespace Seese

/-- Mählmann, arXiv:2501.13903, Lemma 5.4. We need only the implication
from independence to universality, for MSO on finite graphs. -/
def Literature.Mahlmann : Prop :=
  ∀ C : Set Graph, ¬ MSODependent C → MSOBelow Set.univ C

def Corollary25 : Prop :=
  ∀ C : Set Graph, (MSODependent C ↔ ∃ k, ∀ G ∈ C, G.WidthLE k) ∧
    (UnboundedCliqueWidth C →
      ∃ (k : ℕ) (φ : PlainMSO 2 k), φ.HasIP (p := 1) (q := 1) C)

/-- A bounded-width class comes from trees. If it had the independence
property, composing two transductions would put all graphs below trees,
contrary to the strict step from trees to graphs in the counting hierarchy. -/
theorem dependent_of_bounded
    (independent : Literature.Mahlmann) (ce : Hierarchy.FromTrees)
    (strict : Hierarchy.StrictList CMSOBelow)
    (C : Set Graph) (bound : Hierarchy.WidthBound C) : MSODependent C := by
  by_contra h
  have all : CMSOBelow Set.univ C := mso_to_cmso (independent C h)
  exact (strict .trees .graphs trivial).2 (all.trans (ce C bound))

theorem corollary25_from_literature
    (main : ∀ C : Set Graph, UnboundedCliqueWidth C → TransducesAll C)
    (independent : Literature.Mahlmann) (ce : Hierarchy.FromTrees)
    (strict : Hierarchy.StrictList CMSOBelow) :
    Corollary25 := by
  intro C
  have binary := fun h => Dependence.binary_of_all (main C h)
  refine ⟨⟨?_, dependent_of_bounded independent ce strict C⟩, binary⟩
  intro h
  by_contra unbounded
  obtain ⟨k, φ, ip⟩ := binary unbounded
  exact h 1 1 k φ ip

end Seese
