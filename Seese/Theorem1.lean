module

public import Seese.FiniteMain
public import Seese.Theorem13
public import Seese.MinorFormula
public import Seese.Literature
public import Seese.Transduction
public import Seese.RankWidth
public import Seese.FiniteRamsey
public import Seese.ErdosSzekeres
public import Seese.Ding
public import Seese.Menger
public import Seese.RankParityMSO

/-! The finite theorem in ordinary syntax, with one domain formula
and one adjacency formula. Their number of marks may depend on the class. -/

public section

namespace Seese

/-- All the results we use from the literature, as explicit hypotheses. -/
structure FiniteInputs : Prop where
  ramsey : Literature.Ramsey
  erdosSzekeres : Literature.ErdosSzekeres
  ding : Literature.Ding
  wellLinked : Literature.WellLinkedCriterion
  menger : Literature.Menger
  courcelleOum : Literature.CourcelleOum
  dmt26 : ∀ {C : Set RowMatrix}, MonadicallyDependent C → SquareExclusion C

theorem finite_from_literature (h : FiniteInputs) : Theorem1 :=
  finite_from_activation h.ramsey h.erdosSzekeres h.wellLinked h.menger h.ding
    (activation_from_dmt h.dmt26) (orderedMinor h.courcelleOum)

/-- This version uses only the standard axioms of Lean. -/
theorem theorem1_from_literature (inputs : FiniteInputs)
    (C : Set Graph) (h : UnboundedCliqueWidth C) : TransducesAll C :=
  (finite_from_literature inputs C h).toTransduction

/-- All the graph-theoretic inputs above have standalone proofs. -/
theorem inputs_from_dmt
    (dmt : ∀ {C : Set RowMatrix}, MonadicallyDependent C → SquareExclusion C) :
    FiniteInputs :=
  ⟨provedRamsey, provedErdosSzekeres, provedDing, ⟨Seese.wellLinked⟩,
    provedMenger, courcelleOum, dmt⟩

theorem Literature.inputs : FiniteInputs := inputs_from_dmt Literature.dmt26

theorem finite_graphs : Theorem1 :=
  finite_from_literature Literature.inputs

/-- Theorem 1. The output is a finite simple graph for every assignment
of the unary marks. No copies and no validity test are needed. -/
theorem theorem1 (C : Set Graph) (h : UnboundedCliqueWidth C) : TransducesAll C :=
  theorem1_from_literature Literature.inputs C h

end Seese
