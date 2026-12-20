module

public import Seese.RankCuts
public import Seese.Feasibility

/-! Section 6.2. Activation and full column rank. -/

@[expose] public section

namespace Seese

namespace RowMatrix

/-- When reading v we need only compare it with columns still unread. -/
def againstUnread (M : RowMatrix) (v : M.B) (A : Set M.B) : Prop :=
  v ∈ M.V → (∀ x, x ∉ M.V → x ∈ A) ∧
    ∀ w ∈ M.V, w ∉ A → w ≠ v → ∃ y ∈ A, ¬ (M.E y v ↔ M.E y w)

theorem againstUnread_activation {M : RowMatrix} {r : M.B → ℕ}
    (h : Feasible M.againstUnread r) : M.ActivationOrder r := by
  refine ⟨h.1, ?_⟩
  intro v hv
  refine ⟨(h.2 v hv).1, ?_⟩
  intro w hw hne
  by_cases lt : r w < r v
  · obtain ⟨y,hy,diff⟩ := (h.2 w hw).2 v hv (not_lt.mpr lt.le) hne.symm
    exact ⟨y,lt_trans hy lt,fun he => diff he.symm⟩
  exact (h.2 v hv).2 w hw lt hne

end RowMatrix

namespace Graph

variable {G : Graph} {X Y D V T : Set G.B} {k : ℕ}

theorem MinimalLink.domain (h : G.MinimalLink X Y D k) (hv : V = D \ (X ∪ Y)) :
    X ∪ V = D \ Y := by
  have sub := h.left
  have dj := Set.disjoint_left.mp h.disj
  grind

/-- Full column rank follows by induction, removing one independent column
    from each nonempty subfamily. -/
theorem MinimalLink.full (h : G.MinimalLink X Y D k) (hy : Y.ncard = k)
    (ht : T ⊆ D \ (X ∪ Y)) : G.rank (D \ Y) T = T.ncard := by
  induction T using (measure Set.ncard).wf.induction with
  | h T ih =>
    refine le_antisymm (G.rank_le_cols _ _) ?_
    by_cases hn : T.Nonempty
    · obtain ⟨v,hv,growth⟩ := h.next hy ht hn
      have eq : insert v (T \ {v}) = T := by
        rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hv]
      have inc := rank_growth (G := G) (R := T \ {v}) (S' := D \ Y) (v := v)
        (S := (D \ Y) \ T) (by rwa [eq]) Set.sdiff_subset hv (Set.Subset.refl _)
        (fun bad => bad.2 rfl)
      rw [ih _ (Set.ncard_sdiff_singleton_lt_of_mem hv)
        (Set.sdiff_subset.trans ht)] at inc
      rw [← Set.ncard_sdiff_singleton_add_one hv]
      exact inc
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
      exact Nat.zero_le _

/-- If T consists of the still unread columns, there is a column v in T
    with a distinguishing row for each of the others. -/
theorem MinimalLink.separate (h : G.MinimalLink X Y D k) (hy : Y.ncard = k)
    (hv : V = D \ (X ∪ Y)) (hT : T ⊆ V) (hne : T.Nonempty) :
    ∃ v ∈ T, ∀ w ∈ T, w ≠ v → ∃ x ∈ (X ∪ V) \ T, ¬ (G.E x v ↔ G.E x w) := by
  obtain ⟨v,hvT,growth⟩ := h.next hy (hT.trans hv.subset) hne
  have eq : insert v (T \ {v}) = T := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvT]
  rw [h.domain hv]
  refine ⟨v,hvT,?_⟩
  intro w hw ne
  exact Binary.column_difference G.E _ (T \ {v}) (v := v) (by rw [eq]; exact growth) ⟨hw,ne⟩

theorem MinimalLink.activation (h : G.MinimalLink X Y D k) (hy : Y.ncard = k)
    (hv : V = D \ (X ∪ Y)) : ∃ r, (G.matrix X V).ActivationOrder r := by
  classical
  have := (G.matrix X V).finiteRows
  suffices CanContinue (G.matrix X V).againstUnread by
    obtain ⟨r, hr⟩ := this.feasible
    exact ⟨r, RowMatrix.againstUnread_activation hr⟩
  intro A hA
  by_cases initial : ∀ x, x ∉ (G.matrix X V).V → x ∈ A
  · let T := V \ Subtype.val '' A
    have unread (w : (G.matrix X V).B) (hw : w ∉ A) : w.val ∈ T := by
      refine ⟨Classical.byContradiction (fun n => hw (initial w n)), ?_⟩
      rintro ⟨x,hx,he⟩
      have eq : x = w := Subtype.ext he
      exact hw (eq ▸ hx)
    obtain ⟨a,ha⟩ := hA
    obtain ⟨v, hvt, sep⟩ := h.separate hy hv (T := T) Set.sdiff_subset ⟨a.val,unread a ha⟩
    let u : (G.matrix X V).B := ⟨v,Or.inr hvt.1⟩
    refine ⟨u, fun hx => hvt.2 ⟨u,hx,rfl⟩, fun _ => ⟨initial,?_⟩⟩
    intro w hw nw ne
    obtain ⟨x,hx,diff⟩ := sep w.val (unread w nw) (fun he => ne (Subtype.ext he))
    let y : (G.matrix X V).B := ⟨x,hx.1⟩
    refine ⟨y,Classical.byContradiction (fun ny => hx.2 (unread y ny)),?_⟩
    intro he
    exact diff ⟨fun h' => (he.mp ⟨h',hvt.1⟩).1, fun h' => (he.mpr ⟨h',hw⟩).1⟩
  · by_contra fail
    exact initial fun x hx => Classical.byContradiction fun nx =>
      fail ⟨x,nx,fun hv' => (hx hv').elim⟩

end Graph
end Seese
