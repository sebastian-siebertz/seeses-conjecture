module

public import Seese.RankActivation
public import Seese.RankLinking

/-! Section 6. The matrices from the two ends of a minimal link.
    The original terminal rows are distinct on the middle part. In a
    suitable vertex-minor they are distinct on the opposite side. -/

@[expose] public section

namespace Seese.Graph

variable {G : Graph} {W X Y D V : Set G.B} {k : ℕ}

theorem MinimalLink.distinct (h : G.MinimalLink X Y D k) (hx : X.ncard = k)
    (hH : G.Homogeneous W) (hX : X ⊆ W) (hY : Y ⊆ W) (hv : V = D \ (X ∪ Y)) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ V, ¬ (G.E x v ↔ G.E y v) := by
  intro x hxX y hyX ne
  have high := h.link X h.left (Set.Subset.refl _) h.disj
  obtain ⟨v,hvD,diff⟩ := Binary.full_rows_distinct G.E X (D \ X)
    (hx.le.trans high) x hxX y hyX ne
  refine ⟨v,hv.symm.subset ⟨hvD.1,?_⟩,diff⟩
  rintro (inX | inY)
  · exact hvD.2 inX
  exact diff (hH x (hX hxX) v (hY inY) (fun eq => hvD.2 (eq ▸ hxX))
    y (hX hyX) v (hY inY) (fun eq => hvD.2 (eq ▸ hyX)))

/-- The vertex-minor keeps the specified vertices and gives full rank on X by Y. -/
theorem MinimalLink.minor (h : G.MinimalLink X Y D k) (hx : X.ncard = k) :
    ∃ E, G.VertexMinor D (X ∪ Y) E ∧ Binary.rank E X Y = k := by
  obtain ⟨E,he,lower⟩ := h.link.minor h.left h.right h.disj
  exact ⟨E,he,le_antisymm ((Binary.rank_le_rows E X Y).trans hx.le) lower⟩

theorem bridge (hW : G.WellLinked W) (hH : G.Homogeneous W)
    (hX : X ⊆ W) (hY : Y ⊆ W) (hdisj : Disjoint X Y) (hsize : X.ncard = Y.ncard) :
    ∃ V, G.Bridge X Y V := by
  obtain ⟨D,h⟩ := hW.minimal hX hY hdisj hsize
  let V := D \ (X ∪ Y)
  have hv : V = D \ (X ∪ Y) := rfl
  have hv' : V = D \ (Y ∪ X) := by rw [Set.union_comm]
  refine ⟨V,hdisj,Set.disjoint_sdiff_right.mono_left Set.subset_union_left,
    Set.disjoint_sdiff_right.mono_left Set.subset_union_right,
    h.activation hsize.symm hv, h.flip.activation rfl hv',
    h.distinct rfl hH hX hY hv, h.flip.distinct hsize.symm hH hY hX hv',?_,?_,?_⟩
  · obtain ⟨E, he, hr⟩ := h.minor rfl
    rw [h.domain hv, Set.sdiff_union_of_subset h.right]
    exact ⟨E,he,Binary.full_rows_distinct E X Y hr.ge⟩
  · rw [h.domain hv]
    exact h.full hsize.symm hv.subset
  · rw [h.flip.domain hv']
    exact h.flip.full rfl hv'.subset

end Seese.Graph
