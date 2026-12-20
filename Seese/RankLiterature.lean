module

public import Seese.RankDefs
public import Seese.CliqueWidth

/-! Published inputs for Section 6. The rank arguments in the other modules
    use the rectangular form of submodularity, also for the deletion step. -/

public section

namespace Seese.Literature

/-- Oum and Seymour, in the well-linked set formulation of Dreier, Mählmann
    and Toruńczyk, Facts 18.5 and 18.8. -/
structure WellLinkedCriterion : Prop where
  apply {C : Set Graph} (h : UnboundedCliqueWidth C) (n : ℕ) :
      ∃ G ∈ C, ∃ W : Set G.B, G.WellLinked W ∧ AtLeast W n

end Seese.Literature
