module

public import Seese.RankSubmodular

/-! Local complementation and the auxiliary diagonal entry in Oum's linking
    argument. We only need the vertex-minor version. -/

@[expose] public section

namespace Seese.Graph

/-- The locally complemented graph, on the very same vertex set. -/
def toggle (G : Graph) (v : G.B) : Graph where
  B := G.B
  finiteVertices := G.finiteVertices
  E := complementAt G.E v
  symm := by
    intro x y he
    have e : G.E x y ↔ G.E y x := ⟨G.symm,G.symm⟩
    unfold complementAt at *
    grind
  loopless := by
    intro x
    simp [complementAt,G.loopless]

variable {G : Graph} {D D' A C X Y : Set G.B} {v : G.B} {R : G.B → G.B → Prop} {k : ℕ}

theorem LocallyEquivalent.lift (ss : D' ⊆ D) (loc : G.LocallyEquivalent D' R) :
    G.LocallyEquivalent D R := by
  induction loc with
  | start => exact .start
  | step _ hv ih => exact .step ih (ss hv)

theorem LocallyEquivalent.lift_toggle (ss : D' ⊆ D)
    (hv : v ∈ D) (loc : (G.toggle v).LocallyEquivalent D' R) :
    G.LocallyEquivalent D R := by
  induction loc using LocallyEquivalent.rec (G := G.toggle v) with
  | start => exact .step .start hv
  | step _ hx ih => exact .step ih (ss hx)

/-- Insert a one at the diagonal position indexed by v. -/
def corner (G : Graph) (v x y : G.B) : Prop := G.E x y ∨ (x = v ∧ y = v)

theorem corner_rank (G : Graph) (v : G.B) {A C : Set G.B} (hd : Disjoint A C) :
    Binary.rank (G.corner v) A C = G.rank A C := by
  apply Binary.rank_congr
  intro x hx y hy
  have ne : x ≠ y := fun e => Set.disjoint_left.mp hd hx (e ▸ hy)
  unfold corner
  grind

/-- Padding a rectangle by a row and a column of zeros costs no rank. -/
theorem rank_padding (G : Graph) (A C : Set G.B) (v : G.B) :
    Binary.rank (fun x y => x ≠ v ∧ y ≠ v ∧ G.E x y)
      (insert v A) (insert v C) ≤ G.rank A C := by
  classical
  obtain ⟨f,g,hfg⟩ := Binary.factors_rank G.E A C
  apply Binary.rank_le
  refine ⟨fun x => if x = v then fun _ => False else f x,
    fun y => if y = v then fun _ => False else g y, ?_⟩
  intro x hx y hy
  by_cases xv : x = v
  · simp [xv,Binary.dot_zero]
  by_cases yv : y = v
  · simp [yv,Binary.dot_zero_right]
  simpa [xv,yv] using! hfg x (hx.resolve_left xv) y (hy.resolve_left yv)

/-- One outer product converts the padded cut of the complemented graph
    into a rectangle with the extra row and column of v. -/
theorem corner_toggle (G : Graph) (v : G.B) {A C : Set G.B} (hd : Disjoint A C) :
    Binary.rank (G.corner v) (insert v A) (insert v C) ≤ (G.toggle v).rank A C + 1 := by
  apply le_trans _ (Nat.add_le_add_right ((G.toggle v).rank_padding A C v) 1)
  apply Binary.rank_plus_one (fun x => x = v ∨ G.E v x) (fun y => y = v ∨ G.E v y)
  intro x hx y hy
  change G.corner v x y ↔ ¬ ((_ ∧ _) ↔ x ≠ v ∧ y ≠ v ∧ complementAt G.E v x y)
  have e : G.E x y ↔ G.E y x := ⟨G.symm,G.symm⟩
  have overlap := Set.disjoint_left.mp hd
  unfold corner complementAt
  grind

end Seese.Graph
