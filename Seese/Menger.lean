module

public import Seese.GraphPaths
public import Mathlib.Data.Set.Card

/-! The finite vertex form of Menger's theorem. Delete an edge and apply
    induction. If this leaves a small separator, the two ends of the edge
    must lie on opposite sides. Use induction on the two sides separately
    and join the resulting paths at the separator and across that edge. -/

@[expose] public section

namespace Seese.Menger

variable {B : Type} {E F : B → B → Prop} {X Y S A : Set B} {h : ℕ} {u v : B}

def Small (E : B → B → Prop) (X Y : Set B) (h : ℕ) : Prop :=
  ∃ S A : Set B, S.ncard < h ∧ X \ S ⊆ A ∧ (∀ y ∈ Y \ S, y ∉ A) ∧
    ∀ x y, x ∉ S → y ∉ S → E x y → x ∈ A → y ∈ A

/-- The vertex supports are disjoint, including their endpoints.
    Within each walk repeated vertices do not matter. -/
structure Walks (E : B → B → Prop) (X Y : Set B) (h : ℕ) where
  p : Fin h → ℕ → B
  n : Fin h → ℕ
  start : ∀ i, p i 0 ∈ X
  finish : ∀ i, p i (n i) ∈ Y
  step : ∀ i l, l < n i → E (p i l) (p i (l+1))
  disj : ∀ ⦃i j t s⦄, t ≤ n i → s ≤ n j → p i t = p j s → i = j

theorem Small.flip (sm : Small E X Y h) (sym : ∀ x y, E x y → E y x) : Small E Y X h := by
  obtain ⟨S, A, size, left, right, closed⟩ := sm
  refine ⟨S, Aᶜ, size, fun y hy => right y hy, fun x hx neg => neg (left hx), ?_⟩
  exact fun x y nx ny e neg ay => neg (closed y x ny nx (sym x y e) ay)

theorem Walks.mono (w : Walks E X Y h) (sub : ∀ x y, E x y → F x y) :
    Nonempty (Walks F X Y h) :=
  ⟨⟨w.p, w.n, w.start, w.finish, fun i l lt => sub _ _ (w.step i l lt), w.disj⟩⟩

abbrev Walks.last (w : Walks E X Y h) (i : Fin h) := w.p i (w.n i)

theorem Walks.unique (w : Walks E X Y h) : Function.Injective w.last :=
  fun _ _ e => w.disj le_rfl le_rfl e

theorem Walks.covers [Finite B] (w : Walks E X Y h) (small : Y.ncard ≤ h) :
    ∀ y ∈ Y, ∃ i, w.last i = y := by
  have sub : Set.range w.last ⊆ Y := Set.range_subset_iff.mpr w.finish
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_range_of_injective w.unique, Nat.card_fin]; exact small)
  exact fun y hy => eq.symm.subset hy

theorem Walks.terminal [Finite B] (w : Walks E X Y h) (small : Y.ncard ≤ h)
    {i : Fin h} {t : ℕ} (ht : t ≤ w.n i) (hy : w.p i t ∈ Y) :
    w.last i = w.p i t := by
  obtain ⟨j, hj⟩ := w.covers small _ hy
  obtain rfl := w.disj ht (le_refl _) hj.symm
  exact hj

def onSide (E : B → B → Prop) (A S : Set B) (x y : B) : Prop :=
  x ∈ A ∪ S ∧ y ∈ A ∪ S ∧ E x y

theorem Walks.side (w : Walks (onSide E A S) X Y h) (left : X \ S ⊆ A)
    {i : Fin h} {t : ℕ} (ht : t ≤ w.n i) : w.p i t ∈ A ∪ S := by
  cases t with
  | zero =>
    by_cases sy : w.p i 0 ∈ S
    · exact .inr sy
    exact .inl (left ⟨w.start i, sy⟩)
  | succ t => exact (w.step i t ht).2.1

theorem lift_small (left : X \ S ⊆ A) (right : ∀ y ∈ Y \ S, y ∉ A)
    (cross : ∀ x y, x ∉ S → y ∉ S → E x y → x ∈ A → y ∉ A → x = u)
    (sm : Small (onSide E A S) X (insert u S) h) : Small E X Y h := by
  obtain ⟨T, W, size, a, b, closed⟩ := sm
  have ns {x} (nx : x ∉ T) (wx : x ∈ W) : x ∉ S :=
    fun sx => b x ⟨.inr sx, nx⟩ wx
  refine ⟨T, W ∩ A, size, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨a hx, left ⟨hx.1, ns hx.2 (a hx)⟩⟩
  · intro y hy wy
    exact right y ⟨hy.1, ns hy.2 wy.1⟩ wy.2
  intro x y nx ny e wx
  have ay : y ∈ A ∪ S := by
    by_cases sy : y ∈ S
    · exact .inr sy
    left
    by_contra neg
    exact b x ⟨.inl (cross x y (ns nx wx.1) sy e wx.2 neg), nx⟩ wx.1
  have wy := closed x y nx ny ⟨.inl wx.2, ay, e⟩ wx.1
  exact ⟨wy, ay.resolve_right (ns ny wy)⟩


/-- Join two walks running towards each other. At a shared endpoint
    there is no extra step, otherwise use the one connecting edge. -/
private theorem splice (sym : ∀ x y, E x y → E y x)
    (p q : ℕ → B) (n m : ℕ)
    (pstep : ∀ t, t < n → E (p t) (p (t+1)))
    (qstep : ∀ t, t < m → E (q t) (q (t+1)))
    (seam : p n = q m ∨ E (p n) (q m)) :
    ∃ r : ℕ → B, ∃ l : ℕ, r 0 = p 0 ∧ r l = q 0 ∧
      (∀ t, t < l → E (r t) (r (t+1))) ∧
      ∀ t, t ≤ l → (∃ i, i ≤ n ∧ r t = p i) ∨ ∃ j, j ≤ m ∧ r t = q j := by
  classical
  let l := if p n = q m then n + m else n + 1 + m
  let r := fun t => if t ≤ n then p t else q (l - t)
  have short (t) (ht : t ≤ n) : r t = p t := ite_eq_left ht
  have long (t) (ht : n < t) : r t = q (l - t) := ite_eq_right (not_le.mpr ht)
  have bounds : n + m ≤ l ∧ l ≤ n + 1 + m := by unfold l; split <;> omega
  have tail (t) (ht : n < t ∨ (p n = q m ∧ t = n)) : r t = q (l - t) := by
    rcases ht with lt | ⟨eq, rfl⟩
    · exact long _ lt
    rw [short _ le_rfl, eq, show l - t = m by simp [l, eq]]
  refine ⟨r, l, short 0 (Nat.zero_le _), ?_, ?_, ?_⟩
  · have endcase : n < l ∨ (p n = q m ∧ l = n) := by
      unfold l
      split <;> simp_all only [true_and] <;> omega
    rw [tail _ endcase, Nat.sub_self]
  · intro t h
    by_cases lt : t < n
    · rw [short _ lt.le, short _ lt]
      exact pstep _ lt
    by_cases mid : t = n ∧ p n ≠ q m
    · obtain ⟨rfl, ne⟩ := mid
      rw [short _ le_rfl, long _ (Nat.lt_succ_self _),
        show l - (t+1) = m by simp [l, ne]]
      exact seam.resolve_left ne
    have right : n < t ∨ (p n = q m ∧ t = n) := by
      by_cases eq : t = n
      · exact .inr ⟨by_contra (fun ne => mid ⟨eq, ne⟩), eq⟩
      exact .inl (by omega)
    have spare : l - (t+1) < m := by
      rcases right with lt | ⟨eq, _⟩
      · omega
      have ll := show l = n + m by simp [l, eq]
      omega
    rw [tail _ right, long _ (show n < t+1 by omega),
      show l - t = l - (t+1) + 1 by omega]
    exact sym _ _ (qstep _ spare)
  intro t _
  by_cases le : t ≤ n
  · exact .inl ⟨t, le, short t le⟩
  exact .inr ⟨_, by omega, long t (lt_of_not_ge le)⟩

private theorem combine (sym : ∀ x y, E x y → E y x)
    (p : Walks (onSide E A S) X (insert u S) h)
    (q : Walks (onSide E Aᶜ S) Y (insert v S) h)
    (f : Fin h → Fin h) (inj : Function.Injective f)
    (join : ∀ i, p.last i = q.last (f i) ∨ E (p.last i) (q.last (f i)))
    (meet : ∀ i j t l, t ≤ p.n i → l ≤ q.n (f j) → p.p i t = q.p (f j) l → i = j) :
    Nonempty (Walks E X Y h) := by
  have each (i : Fin h) := splice sym (p.p i) (q.p (f i)) (p.n i) (q.n (f i))
    (fun t l => (p.step i t l).2.2) (fun t l => (q.step (f i) t l).2.2) (join i)
  choose r n hr using each
  refine ⟨⟨r, n, ?_, ?_, fun i => (hr i).2.2.1, ?_⟩⟩
  · intro i
    rw [(hr i).1]
    exact p.start _
  · intro i
    rw [(hr i).2.1]
    exact q.start _
  intro i j t l ht hl eq
  rcases (hr i).2.2.2 t ht with ⟨a, ha, e⟩ | ⟨a, ha, e⟩ <;>
    rcases (hr j).2.2.2 l hl with ⟨b, hb, e'⟩ | ⟨b, hb, e'⟩ <;> rw [e, e'] at eq
  · exact p.disj ha hb eq
  · exact meet i j _ _ ha hb eq
  · exact (meet j i _ _ hb ha eq.symm).symm
  exact inj (q.disj ha hb eq)


/-- Each of the two systems must use every terminal in the enlarged separator.
    This forces a unique pairing, including for walks of length zero. -/
private theorem joinSides [Finite B] (sym : ∀ x y, E x y → E y x)
    (left : X \ S ⊆ A) (right : Y \ S ⊆ Aᶜ)
    (nu : u ∉ S) (nv : v ∉ S) (e : E u v) (small : S.ncard < h)
    (p : Walks (onSide E A S) X (insert u S) h)
    (q : Walks (onSide E Aᶜ S) Y (insert v S) h) :
    Nonempty (Walks E X Y h) := by
  have sp : (insert u S).ncard ≤ h := (Set.ncard_insert_le _ _).trans small
  have sq : (insert v S).ncard ≤ h := (Set.ncard_insert_le _ _).trans small
  have pick (i : Fin h) : ∃ j, (p.last i = q.last j ∧ p.last i ∈ S) ∨
      (p.last i = u ∧ q.last j = v) := by
    rcases (show p.last i = u ∨ p.last i ∈ S from p.finish i) with eq | inside
    · obtain ⟨j, hj⟩ := q.covers sq v (Set.mem_insert _ _)
      exact ⟨j, .inr ⟨eq, hj⟩⟩
    obtain ⟨j, hj⟩ := q.covers sq (p.last i) (.inr inside)
    exact ⟨j, .inl ⟨hj.symm, inside⟩⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j eq
    have same := congrArg q.last eq
    apply p.unique
    rcases hf i with ⟨ei, si⟩ | ⟨pi, qi⟩ <;> rcases hf j with ⟨ej, sj⟩ | ⟨pj, qj⟩
    · exact ei.trans (same.trans ej.symm)
    · exact (nv ((ei.trans (same.trans qj)) ▸ si)).elim
    · exact (nv ((ej.trans (same.symm.trans qi)) ▸ sj)).elim
    exact pi.trans pj.symm
  apply combine sym p q f inj
  · intro i
    rcases hf i with ⟨eq, _⟩ | ⟨a, b⟩
    · exact .inl eq
    exact .inr (by rw [a, b]; exact e)
  intro i j t l ht hl eq
  have common : p.p i t ∈ S := by
    by_contra neg
    have a := (p.side left ht).resolve_right neg
    have b := q.side right hl
    rw [← eq] at b
    exact (b.resolve_right neg) a
  have pi := p.terminal sp ht (.inr common)
  have qj := q.terminal sq hl (.inr (eq ▸ common))
  rcases hf i with ⟨ei, _⟩ | ⟨ui, _⟩
  · exact inj (q.unique (ei.symm.trans (pi.trans (eq.trans qj.symm))))
  exact (nu ((pi.symm.trans ui) ▸ common)).elim

private theorem trivial_walks [Finite B] (s : h ≤ (X ∩ Y).ncard) :
    Nonempty (Walks E X Y h) := by
  classical
  let _ := Fintype.ofFinite ↥(X ∩ Y)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin h) (β := ↥(X ∩ Y)) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact s)
  exact ⟨⟨fun i _ => (e i).val, fun _ => 0, fun i => (e i).property.1,
    fun i => (e i).property.2, fun _ _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ _ _ _ _ eq => e.injective (Subtype.ext eq)⟩⟩

private def pairs (E : B → B → Prop) : Set (B × B) := {e | E e.1 e.2}

private theorem fewer [Finite B] (sub : ∀ x y, F x y → E x y) (e : E u v) (f : ¬ F u v) :
    (pairs F).ncard < (pairs E).ncard :=
  Set.ncard_lt_ncard ⟨fun p h => sub p.1 p.2 h, fun le => f (le (a := (u,v)) e)⟩


private theorem crossing {a b : B} (sym : ∀ x y, E x y → E y x)
    (drop : ∀ x y, F x y ↔ E x y ∧ ¬ (x = a ∧ y = b ∨ x = b ∧ y = a))
    (no : ¬ Small E X Y h) (small : S.ncard < h) (left : X \ S ⊆ A)
    (right : ∀ y ∈ Y \ S, y ∉ A)
    (closed : ∀ x y, x ∉ S → y ∉ S → F x y → x ∈ A → y ∈ A) :
    ∃ u v, u ∉ S ∧ v ∉ S ∧ u ∈ A ∧ v ∉ A ∧ E u v ∧
      (∀ x y, x ∉ S → y ∉ S → E x y → x ∈ A → y ∉ A → x = u) ∧
      (∀ x y, x ∉ S → y ∉ S → E x y → x ∈ Aᶜ → y ∉ Aᶜ → x = v) := by
  have fails : ¬ ∀ x y, x ∉ S → y ∉ S → E x y → x ∈ A → y ∈ A :=
    fun h => no ⟨S, A, small, left, right, h⟩
  push Not at fails
  obtain ⟨u, v, nu, nv, e, au, bv⟩ := fails
  have only (x y) (nx : x ∉ S) (ny : y ∉ S) (ex : E x y) (ax : x ∈ A) (by' : y ∉ A) :
      x = a ∧ y = b ∨ x = b ∧ y = a :=
    by_contra fun neg => by' (closed x y nx ny ((drop x y).mpr ⟨ex, neg⟩) ax)
  have uniq (x y) (nx : x ∉ S) (ny : y ∉ S) (ex : E x y) (ax : x ∈ A) (by' : y ∉ A) :
      x = u ∧ y = v := by
    rcases only u v nu nv e au bv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases only x y nx ny ex ax by' with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨hx, hy⟩
    · exact (bv (hx ▸ ax)).elim
    · exact (bv (hx ▸ ax)).elim
    exact ⟨hx, hy⟩
  exact ⟨u, v, nu, nv, au, bv, e, fun x y nx ny ex ax by' =>
      (uniq x y nx ny ex ax by').1,
    fun x y nx ny ex bx ay => (uniq y x ny nx (sym x y ex) (by_contra ay) bx).2⟩


/-- Use the stronger version allowing intersecting terminal sets. This lets
    us apply induction even if the new separator meets X or Y. -/
theorem pack [Finite B] (sym : ∀ x y, E x y → E y x) (no : ¬ Small E X Y h) :
    Nonempty (Walks E X Y h) := by
  induction E using (measure (fun R : B → B → Prop => (pairs R).ncard)).wf.induction
      generalizing X Y with
  | h E ih =>
    by_cases has : ∃ a b, E a b
    · obtain ⟨a, b, e⟩ := has
      let F := fun x y => E x y ∧ ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)
      have sub (x y) (f : F x y) : E x y := f.1
      have less := fewer sub e (fun f => f.2 (.inl ⟨rfl, rfl⟩))
      have symF : ∀ x y, F x y → F y x := by
        rintro x y ⟨f, ne⟩
        exact ⟨sym _ _ f, fun eq => ne (eq.symm.imp And.symm And.symm)⟩
      by_cases sm : Small F X Y h
      · obtain ⟨S, A, small, left, right, closed⟩ := sm
        obtain ⟨u, v, nu, nv, au, bv, edge, lu, rv⟩ := crossing (a := a) (b := b) sym
          (fun _ _ => Iff.rfl) no small left right closed
        have side_sym (U : Set B) : ∀ x y, onSide E U S x y → onSide E U S y x :=
          fun _ _ f => ⟨f.2.1, f.1, sym _ _ f.2.2⟩
        have l : (pairs (onSide E A S)).ncard < (pairs E).ncard :=
          fewer (fun _ _ f => f.2.2) edge (fun f => bv (f.2.1.resolve_right nv))
        have r : (pairs (onSide E Aᶜ S)).ncard < (pairs E).ncard :=
          fewer (fun _ _ f => f.2.2) edge (fun f => (f.1.resolve_right nu) au)
        have right' : Y \ S ⊆ Aᶜ := fun _ h => right _ h
        have left' : ∀ x ∈ X \ S, x ∉ Aᶜ := fun x h hx => hx (left h)
        have noL : ¬ Small (onSide E A S) X (insert u S) h :=
          fun sep => no (lift_small left right lu sep)
        have noR : ¬ Small (onSide E Aᶜ S) Y (insert v S) h :=
          fun sep => no ((lift_small right' left' rv sep).flip sym)
        obtain ⟨p⟩ := ih _ l (side_sym A) noL
        obtain ⟨q⟩ := ih _ r (side_sym Aᶜ) noR
        exact joinSides sym left right' nu nv edge small p q
      obtain ⟨w⟩ := ih F less symF sm
      exact w.mono sub
    apply trivial_walks
    by_contra! small
    exact no ⟨X ∩ Y, X, small, fun _ h => h.1, fun _ h x => h.2 ⟨x, h.1⟩,
      fun x y _ _ e => (has ⟨x, y, e⟩).elim⟩

theorem separate [Finite B] (sym : ∀ x y, E x y → E y x) (sm : Small E X Y h) :
    Separated X Y E h := by
  classical
  obtain ⟨S, A, size, left, right, closed⟩ := sm
  let _ := Fintype.ofFinite S
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥S) (β := Fin h) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact size.le)
  exact ⟨S, A, ⟨f, f.injective⟩, left, right, fun x y nx ny e =>
    ⟨closed x y nx ny e, closed y x ny nx (sym x y e)⟩⟩

end Seese.Menger

namespace Seese

theorem provedMenger : Literature.Menger := by
  constructor
  intro B _ E sym _ X Y _ h
  by_cases sm : Menger.Small E X Y h
  · exact .inl (Menger.separate sym sm)
  right
  obtain ⟨w⟩ := Menger.pack sym sm
  let P := fun i => {x | ∃ t, t ≤ w.n i ∧ w.p i t = x}
  refine ⟨P, w.p, w.n, ?_, fun i => ⟨w.start i, w.finish i⟩,
    fun _ t h => ⟨t, h, rfl⟩, w.step⟩
  rintro i j _ ⟨t, ht, rfl⟩ ⟨l, hl, e⟩
  exact w.disj ht hl e.symm

end Seese
