module

public import Seese.RankLocal

/-! The direction of Oum's linking theorem used in Section 6, from cut
    lower bounds to a vertex-minor on the chosen terminals. -/

@[expose] public section

namespace Seese.Graph

variable {G : Graph} {X Y D U : Set G.B} {v : G.B} {k : ℕ}

private theorem deficient (h : ¬ G.Linked X Y D k) :
    ∃ U ⊆ D, X ⊆ U ∧ Disjoint U Y ∧ G.rank U (D \ U) < k := by
  classical
  by_contra fail
  apply h
  intro U sub hx hd
  exact le_of_not_gt (fun lt => fail ⟨U,sub,hx,hd,lt⟩)

private theorem lower (h : G.Linked X Y D k) (v : G.B) (sub : U ⊆ D)
    (hx : X ⊆ U) (hd : Disjoint U Y) :
    k ≤ Binary.rank (G.corner v) U (D \ U) := by
  rw [G.corner_rank v Set.disjoint_sdiff_right]
  exact h _ sub hx hd

/-- At least one of deletion and local complementation followed by deletion
    preserves the lower bound. If both had a deficient cut, the two cuts
    in the submodular inequality would contradict the original lower bound. -/
theorem Linked.remove (h : G.Linked X Y D k) (hv : v ∈ D) (ny : v ∉ Y) :
    G.Linked X Y (D \ {v}) k ∨ (G.toggle v).Linked X Y (D \ {v}) k := by
  classical
  by_cases good : G.Linked X Y (D \ {v}) k
  · exact .inl good
  right
  by_contra bad
  obtain ⟨A,ha,xa,ay,defA⟩ := deficient good
  obtain ⟨C,hc,xc,cy,defC⟩ := deficient (G := G.toggle v) bad
  change C ⊆ D \ {v} at hc
  change X ⊆ C at xc
  change Disjoint C Y at cy
  let P := (D \ {v}) \ A
  let Q := (D \ {v}) \ C
  have sm := Binary.submodular (G.corner v) A P (insert v C) (insert v Q)
  have h1 := lower h v (U := A ∪ insert v C)
    (Set.union_subset (ha.trans Set.sdiff_subset) (Set.insert_subset hv (hc.trans Set.sdiff_subset)))
    (xa.trans Set.subset_union_left)
    (Set.disjoint_union_left.mpr ⟨ay,Set.disjoint_insert_left.mpr ⟨ny,cy⟩⟩)
  have h2 := lower h v (U := A ∩ insert v C) (by grind) (by grind)
    (ay.mono_left Set.inter_subset_left)
  have e1 : P ∩ insert v Q = D \ (A ∪ insert v C) := by unfold P Q; grind
  have e2 : P ∪ insert v Q = D \ (A ∩ insert v C) := by unfold P Q; grind
  have pd : Disjoint A P := Set.disjoint_sdiff_right
  have qd : Disjoint C Q := Set.disjoint_sdiff_right
  rw [e1,e2,G.corner_rank v pd] at sm
  have bound := G.corner_toggle v qd
  change G.rank A P < k at defA
  change (G.toggle v).rank C Q < k at defC
  omega

private theorem link_aux (n : ℕ) {G : Graph} {X Y D : Set G.B} {k : ℕ}
    (hX : X ⊆ D) (hY : Y ⊆ D) (hdisj : Disjoint X Y) (h : G.Linked X Y D k)
    (size : D.ncard < n) :
    ∃ E, G.VertexMinor D (X ∪ Y) E ∧ k ≤ Binary.rank E X Y := by
  induction n generalizing G with
  | zero => omega
  | succ n ih =>
    by_cases rem : ∃ v ∈ D, v ∉ X ∪ Y
    · obtain ⟨v,hv,nonterminal⟩ := rem
      have xv := Set.subset_sdiff_singleton hX (fun vx => nonterminal (Or.inl vx))
      have ny : v ∉ Y := fun vy => nonterminal (Or.inr vy)
      have yv := Set.subset_sdiff_singleton hY ny
      have small : (D \ {v}).ncard < n :=
        lt_of_lt_of_le (Set.ncard_sdiff_singleton_lt_of_mem hv) (Nat.le_of_lt_succ size)
      rcases h.remove hv ny with plain | toggled
      · obtain ⟨E,⟨sub,R,loc,eq⟩,le⟩ := ih xv yv hdisj plain small
        exact ⟨E,⟨sub.trans Set.sdiff_subset,R,loc.lift Set.sdiff_subset,eq⟩,le⟩
      · obtain ⟨E,⟨sub,R,loc,eq⟩,le⟩ := ih (G := G.toggle v) xv yv hdisj toggled small
        exact ⟨E,⟨sub.trans Set.sdiff_subset,R,
          LocallyEquivalent.lift_toggle Set.sdiff_subset hv loc,eq⟩,le⟩
    have eq : D \ X = Y := by
      have dj := Set.disjoint_left.mp hdisj
      grind
    refine ⟨G.E,⟨Set.union_subset hX hY,G.E,.start,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    have le := h _ hX (Set.Subset.refl X) hdisj
    rw [eq] at le
    exact le

/-- Oum, Rank-width and vertex-minors, Theorem 6.1, direction (1) to (2). -/
theorem Linked.minor (h : G.Linked X Y D k)
    (hX : X ⊆ D) (hY : Y ⊆ D) (hdisj : Disjoint X Y) :
    ∃ E, G.VertexMinor D (X ∪ Y) E ∧ k ≤ Binary.rank E X Y :=
  link_aux (D.ncard + 1) hX hY hdisj h (Nat.lt_succ_self _)

end Seese.Graph
