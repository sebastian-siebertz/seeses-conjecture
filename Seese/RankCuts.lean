module

public import Seese.RankSubmodular

/-! Section 6.2. Take a minimal induced graph joining the two sides.
    For any nonempty set of unread columns, a tight cut will identify the next one. -/

@[expose] public section

namespace Seese.Graph

variable {G : Graph} {X Y D U V T : Set G.B} {k : ℕ}

theorem Linked.flip (h : G.Linked X Y D k) (hX : X ⊆ D) : G.Linked Y X D k := by
  intro U hU hYU hUX
  have le := h (D \ U) Set.sdiff_subset
    (Set.subset_sdiff.mpr ⟨hX,hUX.symm⟩)
    (Set.disjoint_sdiff_left.mono_right hYU)
  rw [Set.sdiff_sdiff_cancel_left hU, G.rank_swap] at le
  exact le

/-- All vertices outside the two terminal sets are necessary. -/
structure MinimalLink (G : Graph) (X Y D : Set G.B) (k : ℕ) : Prop where
  left : X ⊆ D
  right : Y ⊆ D
  disj : Disjoint X Y
  link : G.Linked X Y D k
  critical : ∀ v ∈ D \ (X ∪ Y), ¬ G.Linked X Y (D \ {v}) k

theorem MinimalLink.flip (h : G.MinimalLink X Y D k) : G.MinimalLink Y X D k := by
  refine ⟨h.right, h.left, h.disj.symm, h.link.flip h.left, ?_⟩
  intro v hv h'
  apply h.critical v (by rwa [Set.union_comm])
  exact h'.flip (Set.subset_sdiff_singleton h.right (fun hy => hv.2 (Or.inl hy)))

theorem WellLinked.minimal {W : Set G.B} (hW : G.WellLinked W)
    (hX : X ⊆ W) (hY : Y ⊆ W) (hdisj : Disjoint X Y) (hsize : X.ncard = Y.ncard) :
    ∃ D, G.MinimalLink X Y D X.ncard := by
  let valid : Set (Set G.B) := {D | X ⊆ D ∧ Y ⊆ D ∧ G.Linked X Y D X.ncard}
  have start : Set.univ ∈ valid := by
    refine ⟨Set.subset_univ _, Set.subset_univ _, ?_⟩
    intro U _ hXU hUY
    refine le_trans (le_min ?_ ?_) (hW U)
    · exact Set.ncard_le_ncard (Set.subset_inter hX hXU)
    · rw [hsize]
      exact Set.ncard_le_ncard (Set.subset_sdiff.mpr ⟨hY, hUY.symm⟩)
  obtain ⟨D, ⟨hXD,hYD,hl⟩, hmin⟩ :=
    (measure Set.ncard).wf.has_min valid ⟨_, start⟩
  refine ⟨D, hXD, hYD, hdisj, hl, ?_⟩
  intro v hv hlink
  exact hmin (D \ {v}) ⟨Set.subset_sdiff_singleton hXD (fun hx => hv.2 (Or.inl hx)),
    Set.subset_sdiff_singleton hYD (fun hy => hv.2 (Or.inr hy)), hlink⟩
    (Set.ncard_sdiff_singleton_lt_of_mem hv.1)

structure Tight (G : Graph) (X Y D : Set G.B) (k : ℕ) (U : Set G.B) : Prop where
  sub : U ⊆ D
  contains : X ⊆ U
  misses : Disjoint U Y
  rank_eq : G.rank U (D \ U) = k

theorem MinimalLink.last_tight (h : G.MinimalLink X Y D k) (hy : Y.ncard = k) :
    G.Tight X Y D k (D \ Y) := by
  have contain := Set.subset_sdiff.mpr ⟨h.left,h.disj⟩
  refine ⟨Set.sdiff_subset, contain, Set.disjoint_sdiff_left, le_antisymm ?_
    (h.link _ Set.sdiff_subset contain Set.disjoint_sdiff_left)⟩
  rw [Set.sdiff_sdiff_cancel_left h.right]
  exact (G.rank_le_cols _ _).trans hy.le

theorem MinimalLink.deletion (h : G.MinimalLink X Y D k)
    {v : G.B} (hv : v ∈ D \ (X ∪ Y)) :
    ∃ C ⊆ D \ {v}, X ⊆ C ∧ Disjoint C Y ∧ G.rank C ((D \ {v}) \ C) < k := by
  classical
  by_contra fail
  apply h.critical v hv
  intro C hc hx hd
  exact le_of_not_gt (fun lt => fail ⟨C,hc,hx,hd,lt⟩)

/-- If adding column v raises the rank, the increase persists after adding
    rows and discarding some of the other columns. -/
theorem rank_growth {S S' R : Set G.B} {v : G.B}
    (h : G.rank S R < G.rank S (insert v R)) (hS : S ⊆ S')
    (hv : v ∈ T) (hT : T \ {v} ⊆ R) (hn : v ∉ R) :
    G.rank S' (T \ {v}) < G.rank S' T := by
  have sm : G.rank (S ∪ S') (R ∩ T) + G.rank (S ∩ S') (R ∪ T) ≤
      G.rank S R + G.rank S' T :=
    Binary.submodular G.E S R S' T
  rw [Set.union_eq_self_of_subset_left hS, Set.inter_eq_self_of_subset_left hS,
    show R ∩ T = T \ {v} by grind, show R ∪ T = insert v R by grind] at sm
  omega

/-- Apply the rectangular submodular inequality directly to the tight cut U
    and a deficient cut C in the graph without v. The union gives a genuine
    cut in D. The intersection cut is missing just the column v. -/
theorem MinimalLink.drop (h : G.MinimalLink X Y D k) (hu : G.Tight X Y D k U)
    {v : G.B} (hv : v ∈ U) (hv' : v ∈ D \ (X ∪ Y)) :
    ∃ S ⊆ U, v ∉ S ∧ G.Tight X Y D k S ∧
      G.rank S ((D \ S) \ {v}) < G.rank S (D \ S) := by
  obtain ⟨C,hC,hX,hY,low⟩ := h.deletion hv'
  let R := (D \ {v}) \ C
  have sm : G.rank (U ∪ C) ((D \ U) ∩ R) + G.rank (U ∩ C) ((D \ U) ∪ R) ≤
      G.rank U (D \ U) + G.rank C R :=
    Binary.submodular G.E U (D \ U) C R
  rw [hu.rank_eq, show (D \ U) ∩ R = D \ (U ∪ C) by unfold R; grind,
    show (D \ U) ∪ R = (D \ (U ∩ C)) \ {v} by unfold R; grind] at sm
  have big := h.link (U ∪ C) (Set.union_subset hu.sub (hC.trans Set.sdiff_subset))
    (hu.contains.trans Set.subset_union_left)
    (Set.disjoint_union_left.mpr ⟨hu.misses,hY⟩)
  have miss : v ∉ U ∩ C := fun hc => (hC hc.2).2 rfl
  have dev : v ∈ D \ (U ∩ C) := ⟨hv'.1,miss⟩
  have restored := h.link (U ∩ C) (Set.inter_subset_left.trans hu.sub)
    (Set.subset_inter hu.contains hX) (hu.misses.mono_left Set.inter_subset_left)
  have add := G.rank_insert_col (U ∩ C) ((D \ (U ∩ C)) \ {v})
    (show v ∉ (D \ (U ∩ C)) \ {v} from fun hvv => hvv.2 rfl)
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem dev] at add
  change G.rank C R < k at low
  refine ⟨U ∩ C, Set.inter_subset_left, miss,
    ⟨Set.inter_subset_left.trans hu.sub, Set.subset_inter hu.contains hX,
     hu.misses.mono_left Set.inter_subset_left, ?_⟩, ?_⟩ <;> omega

/-- For any nonempty collection T of unread columns, there is a column v
    independent of the others on the rows already read. -/
theorem MinimalLink.next (h : G.MinimalLink X Y D k) (hy : Y.ncard = k)
    (hT : T ⊆ D \ (X ∪ Y)) (hn : T.Nonempty) :
    ∃ v ∈ T, G.rank ((D \ Y) \ T) (T \ {v}) < G.rank ((D \ Y) \ T) T := by
  let choices : Set (Set G.B) := {U | G.Tight X Y D k U ∧ (U ∩ T).Nonempty}
  have first : D \ Y ∈ choices := by
    obtain ⟨v,hv⟩ := hn
    exact ⟨h.last_tight hy, v, ⟨(hT hv).1,fun vY => (hT hv).2 (Or.inr vY)⟩,hv⟩
  obtain ⟨U,⟨hu,v,hvU,hv⟩,minimal⟩ :=
    (measure Set.ncard).wf.has_min choices ⟨_,first⟩
  obtain ⟨S,hsub,hmiss,hs,growth⟩ := h.drop hu hvU (hT hv)
  have read : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro w hw ht
    exact minimal S ⟨hs,w,hw,ht⟩
      (Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr ⟨v,hvU,hmiss⟩))
  have dev : v ∈ D \ S := ⟨(hT hv).1,hmiss⟩
  have eq : insert v ((D \ S) \ {v}) = D \ S := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem dev]
  refine ⟨v,hv,rank_growth (R := (D \ S) \ {v}) (by rwa [eq])
    (Set.subset_sdiff.mpr ⟨Set.subset_sdiff.mpr ⟨hs.sub,hs.misses⟩,read⟩) hv ?_
    (fun bad => bad.2 rfl)⟩
  exact Set.sdiff_subset_sdiff_left (Set.subset_sdiff.mpr
    ⟨hT.trans Set.sdiff_subset,read.symm⟩)

end Seese.Graph
