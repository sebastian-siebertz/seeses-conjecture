module

public import Seese.ForestDefs

/-! A depth-first ancestor relation. We build it using a root of minimum priority.
    In the remaining graph, the neighbors of that root have first priority. This
    ensures that every component it touches gets attached through its own root.
    Marking all the edges down from the new root gives the same reachability
    relation as marking only the edges to the roots of those components. -/

@[expose] public section

namespace Seese.Forest

variable {B : Type} {D : Set B} {E A F : B → B → Prop}

/-- Outside the domain each point is related only to itself. -/
structure Tree (D : Set B) (A : B → B → Prop) : Prop where
  refl : ∀ x, A x x
  trans : ∀ ⦃x y z⦄, A x y → A y z → A x z
  antisymm : ∀ ⦃x y⦄, A x y → A y x → x = y
  chain : ∀ ⦃x y z⦄, A x z → A y z → A x y ∨ A y x
  inside : ∀ ⦃x y⦄, A x y → x ≠ y → x ∈ D ∧ y ∈ D

theorem Tree.left (t : Tree D A) {x y : B} (h : A x y) (hy : y ∈ D) : x ∈ D := by
  by_cases e : x = y
  · exact e.symm ▸ hy
  exact (t.inside h e).1

theorem Tree.right (t : Tree D A) {x y : B} (h : A x y) (hx : x ∈ D) : y ∈ D := by
  by_cases e : x = y
  · exact e ▸ hx
  exact (t.inside h e).2

theorem lowest (r : B → ℕ) {D : Set B} (hd : D.Nonempty) :
    ∃ a ∈ D, ∀ b ∈ D, r a ≤ r b := by
  obtain ⟨a, ha⟩ := hd
  induction a using (measure r).wf.induction with
  | h a ih =>
    by_cases h : ∃ b ∈ D, r b < r a
    · obtain ⟨b, hb, lt⟩ := h
      exact ih b lt hb
    exact ⟨a, ha, fun b hb => Nat.le_of_not_gt fun lt => h ⟨b, hb, lt⟩⟩

private def Priority (D : Set B) (A : B → B → Prop) (p : B → ℕ) : Prop :=
  ∀ z ∈ D, ∃ t, A t z ∧ ∀ a, A a z → A t a ∧ p t ≤ p a

private def Spans (D : Set B) (E A : B → B → Prop) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, E x y → A x y ∨ A y x

private def Uses (D : Set B) (E F : B → B → Prop) : Prop :=
  ∀ x y, F x y → x ∈ D ∧ y ∈ D ∧ E x y

private def Attach (r : B) (U : Set B) (E A : B → B → Prop) (x y : B) : Prop :=
  A x y ∨ x = r ∧ ∃ n ∈ U, E r n ∧ A n y

private def Extend (r : B) (U : Set B) (E F : B → B → Prop) (x y : B) : Prop :=
  F x y ∨ x = r ∧ y ∈ U ∧ E r y

variable {r : B} {U : Set B}

private theorem isolated (tr : Tree U A) (hr : r ∉ U) {x : B} (h : A x r) : x = r := by
  by_contra ne
  exact hr (tr.inside h ne).2

private theorem attach_trans (tr : Tree U A) (hr : r ∉ U) {x y z : B}
    (a : Attach r U E A x y) (b : Attach r U E A y z) : Attach r U E A x z := by
  rcases a with a | ⟨rfl, n, hn, en, an⟩
  · rcases b with b | ⟨rfl, w⟩
    · exact .inl (tr.trans a b)
    exact .inr ⟨isolated tr hr a, w⟩
  · rcases b with b | ⟨rfl, _⟩
    · exact .inr ⟨rfl, n, hn, en, tr.trans an b⟩
    exact (hr (tr.right an hn)).elim

private theorem attach_anti (tr : Tree U A) (hr : r ∉ U) {x y : B}
    (a : Attach r U E A x y) (b : Attach r U E A y x) : x = y := by
  rcases a with a | ⟨rfl, _⟩
  · rcases b with b | ⟨rfl, _⟩
    · exact tr.antisymm a b
    exact isolated tr hr a
  · rcases b with b | ⟨rfl, _⟩
    · exact (isolated tr hr b).symm
    rfl

private theorem attach_closure (tr : Tree U A) (hr : r ∉ U)
    (hF : A = Relation.ReflTransGen F) :
    Attach r U E A = Relation.ReflTransGen (Extend r U E F) := by
  have sub : ∀ ⦃x y⦄, A x y → Relation.ReflTransGen (Extend r U E F) x y := by
    rw [hF]
    exact fun _ _ h => Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ h
  funext x y
  apply propext
  constructor
  · rintro (a | ⟨rfl, n, hn, en, an⟩)
    · exact sub a
    exact (Relation.ReflTransGen.single (r := Extend _ _ _ F) (Or.inr ⟨rfl, hn, en⟩)).trans
      (sub an)
  · intro h
    induction h with
    | refl => exact .inl (tr.refl _)
    | @tail y z _ b ih =>
      apply attach_trans tr hr ih
      rcases b with b | ⟨rfl, hz, ez⟩
      · exact .inl (hF.symm ▸ Relation.ReflTransGen.single b)
      exact .inr ⟨rfl, z, hz, ez, tr.refl z⟩


open Classical in
private theorem attach (tr : Tree U A) (hr : r ∉ U) (dr : r ∈ D)
    (du : U = {y ∈ D | y ≠ r}) (p : B → ℕ) (pr : ∀ b ∈ D, p r ≤ p b)
    (pri : Priority U A (fun x => if E r x then 0 else p x + 1)) :
    Tree D (Attach r U E A) ∧ Priority D (Attach r U E A) p := by
  let T := Attach r U E A
  have ud : U ⊆ D := fun x hx => (show x ∈ {y ∈ D | y ≠ r} from du ▸ hx).1
  have zr {z : B} (hz : z ∈ D) (hne : z ≠ r) : z ∈ U := by
    rw [du]
    exact ⟨hz, hne⟩
  have desc {z : B} (n : B) (hn : n ∈ U) (en : E r n) (an : A n z)
      {a : B} (h : A a z) : T r a := by
    obtain ⟨t, atz, top⟩ := pri z (tr.right an hn)
    have et : E r t := by
      by_contra ht
      have := (top n an).2
      simp [en, ht] at this
    exact .inr ⟨rfl, t, tr.left atz (tr.right an hn), et, (top a h).1⟩
  have tree : Tree D T := by
    refine ⟨fun x => .inl (tr.refl x), fun _ _ _ => attach_trans tr hr,
      fun _ _ => attach_anti tr hr, ?_, ?_⟩
    · rintro x y z (ax | ⟨rfl, n, hn, en, an⟩) (ay | ⟨rfl, m, hm, em, am⟩)
      · exact (tr.chain ax ay).imp Or.inl Or.inl
      · exact .inr (desc m hm em am ax)
      · exact .inl (desc n hn en an ay)
      exact .inl (.inl (tr.refl _))
    · rintro x y (ax | ⟨rfl, n, hn, en, an⟩) ne
      · exact ⟨ud (tr.inside ax ne).1, ud (tr.inside ax ne).2⟩
      exact ⟨dr, ud (tr.right an hn)⟩
  refine ⟨tree, ?_⟩
  intro z hz
  by_cases az : T r z
  · refine ⟨r, az, ?_⟩
    intro a ha
    refine ⟨?_, pr a (tree.left ha hz)⟩
    rcases tree.chain az ha with h | h
    · exact h
    rcases h with h | ⟨rfl, _⟩
    · rw [isolated tr hr h]
      exact tree.refl _
    exact tree.refl _
  have sub {a} (h : T a z) : A a z := by
    rcases h with h | ⟨rfl, w⟩
    · exact h
    exact (az (.inr ⟨rfl, w⟩)).elim
  have uz := zr hz (fun e => az (e ▸ tree.refl z))
  have no {a} (h : A a z) : ¬ E r a :=
    fun ea => az (.inr ⟨rfl, a, tr.left h uz, ea, h⟩)
  obtain ⟨t, ht, top⟩ := pri z uz
  refine ⟨t, .inl ht, ?_⟩
  intro a ha
  obtain ⟨at', le⟩ := top a (sub ha)
  exact ⟨.inl at', by simpa [no ht, no (sub ha)] using le⟩

private theorem dfs_aux [Finite B] (E : B → B → Prop) (symm : ∀ ⦃x y⦄, E x y → E y x)
    (D : Set B) (p : B → ℕ) :
    ∃ A F, Tree D A ∧ A = Relation.ReflTransGen F ∧ Spans D E A ∧ Uses D E F ∧
      Priority D A p := by
  classical
  let size := fun S : Set B => (Set.toFinite S).toFinset.card
  induction D using (measure size).wf.induction generalizing p with
  | h D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨r, dr, pr⟩ := lowest p h
      let U := {y ∈ D | y ≠ r}
      have hr : r ∉ U := fun h => h.2 rfl
      have ud : U ⊆ D := fun _ h => h.1
      have smaller : size U < size D := by
        apply Finset.card_lt_card
        rw [Set.Finite.toFinset_ssubset, Set.Finite.coe_toFinset]
        exact ⟨ud, fun h => hr (h dr)⟩
      obtain ⟨A, F, tr, hF, span, used, pri⟩ := ih U smaller
        (fun x => if E r x then 0 else p x + 1)
      obtain ⟨tree, top⟩ := attach tr hr dr rfl p pr pri
      refine ⟨_, _, tree, attach_closure tr hr hF, ?_, ?_, top⟩
      · intro x dx y dy e
        by_cases hx : x = r
        · subst x
          by_cases hy : y = r
          · exact .inl (hy ▸ tree.refl y)
          exact .inl (.inr ⟨rfl, y, ⟨dy, hy⟩, e, tr.refl y⟩)
        by_cases hy : y = r
        · subst y
          exact .inr (.inr ⟨rfl, x, ⟨dx, hx⟩, symm e, tr.refl x⟩)
        exact (span x ⟨dx, hx⟩ y ⟨dy, hy⟩ e).imp Or.inl Or.inl
      · rintro x y (f | ⟨rfl, uy, e⟩)
        · obtain ⟨ux, uy, e⟩ := used x y f
          exact ⟨ud ux, ud uy, e⟩
        exact ⟨dr, ud uy, e⟩
    refine ⟨Eq, fun _ _ => False, ?_, ?_, ?_, fun _ _ f => f.elim, ?_⟩
    · refine ⟨Eq.refl, fun _ _ _ => Eq.trans, fun _ _ e _ => e,
        fun _ _ _ a b => Or.inl (a.trans b.symm), fun _ _ a na => (na a).elim⟩
    · funext x y
      apply propext
      constructor
      · rintro rfl
        exact .refl
      intro rel
      cases rel with
      | refl => rfl
      | tail _ impossible => exact impossible.elim
    · exact fun x hx => (h ⟨x, hx⟩).elim
    exact fun x hx => (h ⟨x, hx⟩).elim

/-- Marked directed edges give a forest order by reachability. It compares
    both endpoints of every original edge. -/
theorem dfs [Finite B] (D : Set B) (E : B → B → Prop) (symm : ∀ ⦃x y⦄, E x y → E y x) :
    ∃ A F, Tree D A ∧ A = Relation.ReflTransGen F ∧
      (∀ x ∈ D, ∀ y ∈ D, E x y → A x y ∨ A y x) ∧
      (∀ x y, F x y → x ∈ D ∧ y ∈ D ∧ E x y) := by
  obtain ⟨A, F, tr, hF, span, used, _⟩ := dfs_aux E symm D (fun _ => 0)
  exact ⟨A, F, tr, hF, span, used⟩

end Seese.Forest
