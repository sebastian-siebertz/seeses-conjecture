module

public import Seese.HierarchyLevels
public import Seese.CountingComposition

/-! Corollary 24. We isolate the earlier classification in counting logic
from the passage to ordinary MSO. The three bottom cases are handled here
for arbitrary classes, including classes with no nonempty graph. -/

@[expose] public section

namespace Seese.Hierarchy

abbrev RelationOnClasses := Set Graph → Set Graph → Prop

def Equivalent (R : RelationOnClasses) (C D : Set Graph) : Prop :=
  R C D ∧ R D C

def StrictList (R : RelationOnClasses) : Prop :=
  ∀ i j : Level, i.before j → R i.rep j.rep ∧ ¬ R j.rep i.rep

def Classifies (R : RelationOnClasses) : Prop :=
  ∀ C, ArbitrarilyLarge C → ∃! i : Level, Equivalent R C i.rep

/-- The nontrivial part of the classification concerns classes of unbounded
order. The bounded cases are treated separately below. -/
def Statement : Prop :=
  (∀ D C, MSOBelow D C ↔ CMSOBelow D C) ∧
  StrictList MSOBelow ∧ Classifies MSOBelow

/-- The bounded part of the order has three cases, determined by whether
the class is empty and whether it contains a nonempty graph. -/
def HasVertex (C : Set Graph) : Prop := ∃ G ∈ C, Nonempty G.B

theorem bounded_iff {D C : Set Graph} (hd : BoundedOrder D) :
    MSOBelow D C ↔ (D.Nonempty → C.Nonempty) ∧ (HasVertex D → HasVertex C) := by
  constructor
  · intro h
    have src := source_needed (mso_to_cmso h)
    constructor
    · rintro ⟨H, mem⟩
      obtain ⟨G, g, _⟩ := src H mem
      exact ⟨G, g⟩
    · rintro ⟨H, mem, vertex⟩
      obtain ⟨G, g, hne⟩ := src H mem
      exact ⟨G, g, hne vertex⟩
  · rintro ⟨nonempty, positive⟩
    apply bounded_below hd
    intro H hH
    by_cases v : Nonempty H.B
    · obtain ⟨G, hG, vg⟩ := positive ⟨H, hH, v⟩
      exact ⟨G, hG, fun _ => vg⟩
    · obtain ⟨G, hG⟩ := nonempty ⟨H, hH⟩
      exact ⟨G, hG, fun hv => (v hv).elim⟩

theorem bounded_strictly_below_large {D C : Set Graph}
    (hd : BoundedOrder D) (hc : ArbitrarilyLarge C) :
    MSOBelow D C ∧ ¬ CMSOBelow C D := by
  obtain ⟨G, g, big⟩ := hc 0
  have v : Nonempty G.B := Nat.card_pos_iff.mp big |>.1
  exact ⟨(bounded_iff hd).mpr ⟨fun _ => ⟨G,g⟩, fun _ => ⟨G,g,v⟩⟩,
    fun h => large_iff.mp hc (bounded_output h hd)⟩

def WidthBound (C : Set Graph) : Prop := ∃ k, ∀ G ∈ C, G.WidthLE k

/-- Courcelle and Engelfriet, Corollary 7.38(1), the direction from a
width bound to a transduction. We use only the CMSO version. -/
def FromTrees : Prop := ∀ C, WidthBound C → CMSOBelow C trees

/-- Bojańczyk and Ohlmann, Theorem 1.4 in arXiv:2501.17556v5.
Here height zero has been omitted since that class is bounded in size.
We ask for agreement only on the part below trees, and only for classes
of unbounded order. -/
structure CountingHierarchy : Prop where
  strict : StrictList CMSOBelow
  classify : ∀ C, ArbitrarilyLarge C → ∃ i : Level, Equivalent CMSOBelow C i.rep
  upToTrees : ∀ D C, ArbitrarilyLarge D → ArbitrarilyLarge C →
    CMSOBelow D trees → CMSOBelow C trees → CMSOBelow D C → MSOBelow D C

/-- When the source is above the bounded-width part, Theorem 1 supplies
an MSO transduction for every target. Below it, both classes come from
trees, so the restricted agreement theorem applies. -/
theorem coincide (main : ∀ C, UnboundedCliqueWidth C → TransducesAll C)
    (fromTrees : FromTrees) (bo : CountingHierarchy)
    (D C : Set Graph) : MSOBelow D C ↔ CMSOBelow D C := by
  refine ⟨mso_to_cmso, fun h => ?_⟩
  by_cases small : BoundedOrder D
  · exact bounded_target h small
  have dl := large_iff.mpr small
  have cl := large_iff.mpr (fun b => small (bounded_output h b))
  by_cases bound : WidthBound C
  · have treesC := fromTrees C bound
    exact bo.upToTrees D C dl cl (h.trans treesC) treesC h
  · exact universal_below (main C bound) D

theorem hierarchy_from_literature
    (main : ∀ C, UnboundedCliqueWidth C → TransducesAll C)
    (fromTrees : FromTrees) (bo : CountingHierarchy) :
    Statement := by
  have eqv := coincide main fromTrees bo
  refine ⟨eqv, ?_, ?_⟩
  · intro i j ij
    obtain ⟨forward, strict⟩ := bo.strict i j ij
    exact ⟨(eqv _ _).mpr forward, fun h => strict (mso_to_cmso h)⟩
  · intro C large
    obtain ⟨i, a, b⟩ := bo.classify C large
    refine ⟨i, ⟨(eqv _ _).mpr a, (eqv _ _).mpr b⟩, ?_⟩
    rintro j ⟨left, right⟩
    rcases j.trichotomy i with ji | same | ij
    · exact ((bo.strict j i ji).2 (b.trans (mso_to_cmso left))).elim
    · exact same
    · exact ((bo.strict i j ij).2 ((mso_to_cmso right).trans a)).elim

/-- Bojańczyk and Ohlmann, Corollary 1.2(1). -/
def LinearDichotomy : Prop :=
  ∀ C, WidthBound C → UnboundedLinearWidth C → MSOBelow trees C

theorem trees_of_unbounded_linear
    (main : ∀ C, UnboundedCliqueWidth C → TransducesAll C)
    (bo : LinearDichotomy) (C : Set Graph) (large : UnboundedLinearWidth C) :
    MSOBelow trees C := by
  by_cases bound : WidthBound C
  · exact bo C bound large
  · exact universal_below (main C bound) trees

end Seese.Hierarchy
