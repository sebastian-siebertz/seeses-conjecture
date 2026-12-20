module

public import Seese.RankCuts

/-! The splitting argument of Oum and Seymour, Theorem 5.2, specialized
    to cut-rank. A set of small cut-rank can be split recursively unless
    the graph already has a large well-linked set. -/

@[expose] public section

namespace Seese.Graph

variable {G : Graph} {A B C D S W Z : Set G.B} {k : ℕ}

theorem rank_mono (hA : A ⊆ B) (hC : C ⊆ D) : G.rank A C ≤ G.rank B D := by
  obtain ⟨f,g,fg⟩ := Binary.factors_rank G.E B D
  exact Binary.rank_le G.E A C ⟨f,g,fun x hx y hy => fg x (hA hx) y (hC hy)⟩

/-- The cut-rank of a set in the whole graph. -/
noncomputable def cut (G : Graph) (S : Set G.B) := G.rank S (Set.univ \ S)

theorem cut_compl (G : Graph) (S : Set G.B) : G.cut (Set.univ \ S) = G.cut S := by
  unfold cut
  rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), G.rank_swap]

theorem cut_submodular (G : Graph) (S Z : Set G.B) :
    G.cut (S ∪ Z) + G.cut (S ∩ Z) ≤ G.cut S + G.cut Z := by
  unfold cut
  rw [show Set.univ \ (S ∪ Z) = (Set.univ \ S) ∩ (Set.univ \ Z) by grind,
    Set.sdiff_inter]
  exact Binary.submodular G.E _ _ _ _

/-- Choose a minimal collection of outside columns spanning the cut.
    The rank drops whenever one of them is removed, also in each subset. -/
theorem cut_basis (G : Graph) (S : Set G.B) :
    ∃ W ⊆ Set.univ \ S, W.ncard = G.cut S ∧ ∀ T ⊆ W, G.rank S T = T.ncard := by
  let choices : Set (Set G.B) := {T | T ⊆ Set.univ \ S ∧ G.cut S ≤ G.rank S T}
  obtain ⟨W,⟨hw,le⟩,minimal⟩ := (measure Set.ncard).wf.has_min choices
    ⟨Set.univ \ S, Set.Subset.refl _, le_rfl⟩
  have eq : G.rank S W = G.cut S :=
    le_antisymm (rank_mono (Set.Subset.refl _) hw) le
  have indep (T) (ht : T ⊆ W) : G.rank S T = T.ncard := by
    induction T using (measure Set.ncard).wf.induction with
    | h T ih =>
      refine le_antisymm (G.rank_le_cols S T) ?_
      by_cases non : T.Nonempty
      · obtain ⟨v,hv⟩ := non
        have drop : G.rank S (W \ {v}) < G.rank S W := by
          rw [eq]
          exact lt_of_not_ge (fun bad => minimal (W \ {v})
            ⟨Set.sdiff_subset.trans hw,bad⟩ (Set.ncard_sdiff_singleton_lt_of_mem (ht hv)))
        have inc := rank_growth (G := G) (R := W \ {v}) (S := S)
          (by rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (ht hv)]) (Set.Subset.refl _)
          hv (Set.sdiff_subset_sdiff_left ht) (fun bad => bad.2 rfl)
        rw [ih _ (Set.ncard_sdiff_singleton_lt_of_mem hv) (Set.sdiff_subset.trans ht)] at inc
        rw [← Set.ncard_sdiff_singleton_add_one hv]
        exact inc
      · rw [Set.not_nonempty_iff_eq_empty.mp non,Set.ncard_empty]
        exact Nat.zero_le _
  exact ⟨W, hw, (indep W (Set.Subset.refl _)).symm.trans eq, indep⟩

/-- A deficient cut through the outside basis strictly lowers the cut-rank
    of the part of S on this side. -/
theorem cut_inter_lt (hw : W ⊆ Set.univ \ S)
    (basis : ∀ T ⊆ W, G.rank S T = T.ncard) (low : G.cut Z < (W \ Z).ncard) :
    G.cut (S ∩ Z) < G.cut S := by
  have ge : (W \ Z).ncard ≤ G.cut (S ∪ Z) := by
    rw [← basis _ Set.sdiff_subset]
    exact rank_mono Set.subset_union_left (by grind)
  have := G.cut_submodular S Z
  omega

theorem cut_split (bound : G.cut S ≤ k) (pos : 0 < k)
    (large : ¬ S.Subsingleton)
    (no : ∀ W, W.ncard = k → ¬ G.WellLinked W) :
    ∃ A B, A ∪ B = S ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      G.cut A ≤ k ∧ G.cut B ≤ k := by
  by_cases lt : G.cut S < k
  · have ne : S.Nonempty := by
      by_contra fail
      exact large (by rw [Set.not_nonempty_iff_eq_empty.mp fail]; exact Set.subsingleton_empty)
    obtain ⟨v,hv⟩ := ne
    have single : ({v} : Set G.B) ⊆ S := Set.singleton_subset_iff.mpr hv
    refine ⟨{v}, S \ {v}, Set.union_sdiff_cancel single, Set.disjoint_sdiff_right,
      Set.singleton_nonempty _,?_,?_,?_⟩
    · by_contra fail
      have sub : S ⊆ {v} := by
        intro x hx
        exact Classical.byContradiction fun nx => fail ⟨x,hx,nx⟩
      exact large (fun x hx y hy => (show x = v from sub hx).trans (show y = v from sub hy).symm)
    · apply (G.rank_le_rows {v} _).trans
      rw [Set.ncard_singleton]
      exact pos
    · have step := G.rank_insert_col S (Set.univ \ S) (v := v) (fun bad => bad.2 hv)
      unfold cut
      rw [show Set.univ \ (S \ {v}) = insert v (Set.univ \ S) by grind]
      exact le_trans (rank_mono Set.sdiff_subset (Set.Subset.refl _)) (step.trans lt)
  have eq : G.cut S = k := le_antisymm bound (le_of_not_gt lt)
  obtain ⟨W,hw,size,basis⟩ := G.cut_basis S
  have bad : ∃ Z, G.cut Z < min (W ∩ Z).ncard (W \ Z).ncard := by
    by_contra fail
    exact no W (size.trans eq) (fun Z => le_of_not_gt (fun less => fail ⟨Z,less⟩))
  obtain ⟨Z,hz⟩ := bad
  have left := cut_inter_lt hw basis (lt_of_lt_of_le hz (min_le_right _ _))
  have right : G.cut (S \ Z) < G.cut S := by
    rw [show S \ Z = S ∩ (Set.univ \ Z) by grind]
    apply cut_inter_lt hw basis
    rw [G.cut_compl,show W \ (Set.univ \ Z) = W ∩ Z by grind]
    exact lt_of_lt_of_le hz (min_le_left _ _)
  have union := Set.inter_union_sdiff S Z
  refine ⟨S ∩ Z, S \ Z, union, Set.disjoint_sdiff_right.mono_left Set.inter_subset_right,
    ?_,?_,le_trans left.le bound, le_trans right.le bound⟩
  · by_contra fail
    rw [Set.not_nonempty_iff_eq_empty.mp fail, Set.empty_union] at union
    exact right.ne (congrArg G.cut union)
  · by_contra fail
    rw [Set.not_nonempty_iff_eq_empty.mp fail, Set.union_empty] at union
    exact left.ne (congrArg G.cut union)

end Seese.Graph
