module

public import Seese.FiniteCorollary
public import Seese.CertifiedOutput
public import Seese.BigLift
public import Seese.BigDecidability

/-! Theorem 3. We use the paper's definition of bounded cliquewidth for
countable graphs, a common bound for the finite induced subgraphs. -/

@[expose] public section

namespace Seese

/-- All assignments give finite outputs. Every finite graph occurs. -/
def ExactlyFinite (C : Set BigGraph) : Prop :=
  ∃ (k : ℕ) (τ : BigTransduction k),
    (∀ G ∈ C, ∀ s, Finite (τ.output G s).B) ∧
    ∀ H : Graph, ∃ G ∈ C, ∃ s, τ.Produces G s H

def BoundedOnFiniteParts (C : Set BigGraph) : Prop :=
  ∃ k : ℕ, ∀ G ∈ C, ∀ D : Set G.B, ∀ h : D.Finite, (G.restrict D h).WidthLE k

theorem bounded_iff (C : Set BigGraph) :
    BoundedOnFiniteParts C ↔ ¬ UnboundedCliqueWidth (finiteParts C) := by
  unfold UnboundedCliqueWidth
  rw [not_not]
  constructor
  · rintro ⟨k,bound⟩
    refine ⟨k,?_⟩
    rintro H ⟨G,hG,D,hD,rfl⟩
    exact bound G hG D hD
  · rintro ⟨k,bound⟩
    exact ⟨k,fun G hG D hD => bound _ ⟨G,hG,D,hD,rfl⟩⟩

/-- This reduction does not need a bound on the cardinality of the input.
Only its finite induced subgraphs enter the width hypothesis. -/
theorem exactlyFinite_of_finiteParts {C : Set BigGraph}
    (h : TransducesAll (finiteParts C)) : ExactlyFinite C := by
  obtain ⟨k,τ,hτ⟩ := big_lift h
  exact ⟨k+2,τ.certified,fun G _ => τ.certified_finite G,BigTransduction.certified_all hτ⟩

theorem exactlyFinite_from_literature (inputs : FiniteInputs)
    (C : Set BigGraph) (h : ¬ BoundedOnFiniteParts C) : ExactlyFinite C := by
  rw [bounded_iff,not_not] at h
  exact exactlyFinite_of_finiteParts (theorem1_from_literature inputs _ h)

theorem bounded_from_literature (inputs : FiniteInputs)
    (undec : ¬ DecidableMSOTheory (Set.univ : Set Graph))
    (C : Set BigGraph) (dec : DecidableBigTheory C) : BoundedOnFiniteParts C := by
  by_contra unbounded
  obtain ⟨_,τ,fin,all⟩ := exactlyFinite_from_literature inputs C unbounded
  exact τ.undecidable_of all fin undec dec

/-- Theorem 3, first assertion. -/
theorem countable_transduction (C : Set BigGraph) (_count : ∀ G ∈ C, Countable G.B)
    (h : ¬ BoundedOnFiniteParts C) : ExactlyFinite C :=
  exactlyFinite_from_literature Literature.inputs C h

/-- Theorem 3, second assertion. The logic is full MSO. -/
theorem countable_corollary (C : Set BigGraph) (_count : ∀ G ∈ C, Countable G.B)
    (dec : DecidableBigTheory C) : BoundedOnFiniteParts C :=
  bounded_from_literature Literature.inputs Literature.finiteGraphTheoryUndecidable C dec

end Seese

#print axioms Seese.exactlyFinite_of_finiteParts
#print axioms Seese.bounded_from_literature
#print axioms Seese.countable_corollary
