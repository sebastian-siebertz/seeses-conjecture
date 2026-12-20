module

public import Seese.RankDefs

/-! Elementary properties of binary factor rank. -/

@[expose] public section

namespace Seese.Binary

theorem dot_swap {n : ℕ} (x y : Fin n → Prop) : dot x y ↔ dot y x := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, dot, and_comm, ih (x ∘ Fin.succ) (y ∘ Fin.succ)]

variable {B : Type} [Finite B] (E : B → B → Prop) (X Y : Set B)

theorem factors_rank : Factors E X Y (rank E X Y) := by
  classical
  exact Nat.find_spec (show ∃ n, Factors E X Y n from ⟨_, factors_rows E X Y⟩)

theorem rank_le {n : ℕ} (h : Factors E X Y n) : rank E X Y ≤ n := by
  classical
  exact Nat.find_min' (show ∃ n, Factors E X Y n from ⟨_, factors_rows E X Y⟩) h

theorem rank_le_rows : rank E X Y ≤ X.ncard :=
  rank_le E X Y (factors_rows E X Y)

theorem rank_insert_row {x : B} (hx : x ∉ X) :
    rank E (insert x X) Y ≤ rank E X Y + 1 :=
  rank_le E _ _ (Factors.addRow E (factors_rank E X Y) hx)

theorem rank_repeated_row {x y : B} (hy : y ∈ X)
    (he : ∀ v ∈ Y, E x v ↔ E y v) : rank E (insert x X) Y ≤ rank E X Y := by
  classical
  obtain ⟨f,g,hfg⟩ := factors_rank E X Y
  apply rank_le
  refine ⟨fun z => if z = x then f y else f z, g, ?_⟩
  intro z hz v hv
  by_cases eq : z = x
  · simp only [eq, ↓reduceIte]
    exact (he v hv).trans (hfg y hy v hv)
  simp only [eq, ↓reduceIte]
  exact hfg z (hz.resolve_left eq) v hv

theorem full_rows_distinct (h : X.ncard ≤ rank E X Y) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ Y, ¬ (E x v ↔ E y v) := by
  classical
  intro x hx y hy ne
  by_contra fail
  have he : ∀ v ∈ Y, E x v ↔ E y v := by
    intro v hv
    exact Classical.byContradiction (fun h => fail ⟨v,hv,h⟩)
  have hy' : y ∈ X \ {x} := ⟨hy, ne.symm⟩
  have le := rank_repeated_row E (X \ {x}) Y hy' he
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx] at le
  exact (Set.ncard_sdiff_singleton_lt_of_mem hx).not_ge
    ((h.trans le).trans (rank_le_rows E _ Y))

theorem column_difference {v w : B}
    (h : rank E X Y < rank E X (insert v Y)) (hw : w ∈ Y) :
    ∃ x ∈ X, ¬ (E x v ↔ E x w) := by
  classical
  by_contra fail
  apply h.not_ge
  apply rank_le
  obtain ⟨f,g,hfg⟩ := factors_rank E X Y
  refine ⟨f, fun y => if y = v then g w else g y, ?_⟩
  intro x hx y hy
  by_cases eq : y = v
  · simp only [eq, ↓reduceIte]
    exact Iff.trans (Classical.byContradiction (fun he => fail ⟨x,hx,he⟩)) (hfg x hx w hw)
  simp only [eq, ↓reduceIte]
  exact hfg x hx y (hy.resolve_left eq)

end Seese.Binary

namespace Seese.Graph

variable (G : Graph) (X Y : Set G.B)

theorem rank_le_swap : G.rank X Y ≤ G.rank Y X := by
  obtain ⟨f,g,hfg⟩ := Binary.factors_rank G.E Y X
  apply Binary.rank_le
  refine ⟨g,f,?_⟩
  intro x hx y hy
  exact Iff.trans ⟨G.symm,G.symm⟩ ((hfg y hy x hx).trans (Binary.dot_swap _ _))

theorem rank_swap : G.rank X Y = G.rank Y X :=
  le_antisymm (G.rank_le_swap X Y) (G.rank_le_swap Y X)

theorem rank_le_rows : G.rank X Y ≤ X.ncard := Binary.rank_le_rows G.E _ _

theorem rank_le_cols : G.rank X Y ≤ Y.ncard := (G.rank_le_swap X Y).trans (G.rank_le_rows Y X)

theorem rank_insert_col {v : G.B} (hv : v ∉ Y) :
    G.rank X (insert v Y) ≤ G.rank X Y + 1 := by
  rw [G.rank_swap X (insert v Y), G.rank_swap X Y]
  exact Binary.rank_insert_row G.E Y X hv

end Seese.Graph
