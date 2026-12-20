module

public import Seese.Rectangles

/-! Useful examples in Section 8. We label a test by the formula together
with the bit that the example rules out. The parameters of distinct test
formulas may have different arities. -/

@[expose] public section

namespace Seese

variable {I U B : Type} {Y : I → Type} {n p : ℕ}

private theorem length_filter_split {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter fun x => !(f x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

/-- A monochromatic sublist of size at least p. The palette may repeat colors. -/
private theorem repeated_color {α : Type} (f : α → I) (palette : List I) (l : List α)
    (hall : ∀ a ∈ l, f a ∈ palette) (hpos : 0 < l.length)
    (hlarge : palette.length * p ≤ l.length) :
    ∃ (i : I) (s : List α), s.Sublist l ∧ p ≤ s.length ∧ ∀ a ∈ s, f a = i := by
  classical
  induction palette generalizing l with
  | nil =>
    cases l with
    | nil => exact False.elim (Nat.lt_irrefl 0 hpos)
    | cons x xs => exact False.elim (List.not_mem_nil (hall x List.mem_cons_self))
  | cons i palette ih =>
    let g (a : α) := decide (f a = i)
    by_cases h : p ≤ (l.filter g).length
    · refine ⟨i,l.filter g,List.filter_sublist,h,?_⟩
      intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    have split := length_filter_split l g
    rw [List.length_cons, Nat.succ_mul] at hlarge
    have hall' : ∀ a ∈ l.filter (fun x => !(g x)), f a ∈ palette := by
      intro a ha
      obtain ⟨hm,hne⟩ := List.mem_filter.mp ha
      have neq : f a ≠ i := by simpa [g] using hne
      exact (List.mem_cons.mp (hall a hm)).resolve_left neq
    obtain ⟨j,s,hsub,hsize,heq⟩ := ih _ hall' (by omega) (by omega)
    exact ⟨j,s,hsub.trans List.filter_sublist,hsize,heq⟩

/-- An example contains a signed test index and its parameters.
A true result means that this point is ruled out. -/
def Rejects (T : ∀ i, Y i → B → Prop) (e : Σ i, Y i) (z : B) : Prop :=
  T e.1 e.2 z

/-- A useful example rules out a point that survived all earlier tests. -/
def Useful (R : U → B → Prop) (T : ∀ i, Y i → B → Prop)
    (e : Fin n → Σ i, Y i) (u : U) (j : Fin n) : Prop :=
  ∃ z, R u z ∧ Rejects T (e j) z ∧ ∀ j' < j, ¬ Rejects T (e j') z

/-- A sample is a monochromatic sublist of examples, in reverse order. -/
def Sample (e : Fin n → Σ i, Y i) (i : I) (y : Fin p → Y i) : Prop :=
  ∃ f : Fin p → Fin n, (∀ ⦃a b⦄, a < b → f b < f a) ∧ ∀ s, e (f s) = ⟨i, y s⟩

/-- These finite trials use the examples and formulas alone. In particular
the definition does not mention which tuple u we are trying to hit. -/
def KnowsTrials (R : U → B → Prop) (T : ∀ i, Y i → B → Prop)
    (e : Fin n → Σ i, Y i) (p : ℕ) (Known : Set B) : Prop :=
  ∀ (i : I) (y : Fin p → Y i), Sample e i y →
    ∃ (h : ℕ) (x : Fin h → U) (d : Fin h → Fin p → B),
      MaxRectangle R (T i) y x d ∧ ∀ r s, d r s ∈ Known

variable {R : U → B → Prop} {T : ∀ i, Y i → B → Prop}
    {e : Fin n → Σ i, Y i} {u : U} {Known : Set B}

/-- Select p useful examples of the same kind for the proof only.
The search tries every sample since it cannot detect usefulness. -/
theorem useful_sample (palette : List I) (hall : ∀ i, i ∈ palette)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (hpos : 0 < l.length)
    (hlarge : palette.length * p ≤ l.length) (hu : ∀ j ∈ l, Useful R T e u j) :
    ∃ (i : I) (y : Fin p → Y i), Sample e i y ∧ SuppliesRow R (T i) y u := by
  obtain ⟨i,s,hsub,hsize,heq⟩ := repeated_color (fun j => (e j).1) palette l
    (fun _ _ => hall _) hpos hlarge
  let f (a : Fin p) : Fin n := s[a.rev.val]'(Nat.lt_of_lt_of_le a.rev.isLt hsize)
  have hmem : ∀ a, f a ∈ s := fun a => List.getElem_mem _
  have hanti : (∀ ⦃a b⦄, a < b → f b < f a) := by
    intro a b hab
    exact List.pairwise_iff_getElem.mp (hl.sublist hsub) _ _ _ _ (Fin.rev_lt_rev.mpr hab)
  have hy : ∀ a, ∃ y : Y i, e (f a) = ⟨i,y⟩ := by
    intro a
    have h : (e (f a)).1 = i := heq _ (hmem a)
    subst i
    exact ⟨(e (f a)).2,rfl⟩
  let y := fun a => Classical.choose (hy a)
  have he : ∀ a, e (f a) = ⟨i,y a⟩ := fun a => Classical.choose_spec (hy a)
  refine ⟨i,y,⟨f,hanti,he⟩,?_⟩
  intro a
  obtain ⟨z,hz,hyes,hno⟩ := hu (f a) (hsub.subset (hmem a))
  rw [he a] at hyes
  refine ⟨z,hz,hyes,?_⟩
  intro b hab
  have hn := hno (f b) (hanti hab)
  rw [he b] at hn
  exact hn

/-- Lemma 21. A set containing the search results hits every hidden set
with sufficiently many useful examples, at a point ruled out by an example. -/
theorem useful_hit_sublist (palette : List I) (hall : ∀ i, i ∈ palette)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (hpos : 0 < l.length)
    (hlarge : palette.length * p ≤ l.length)
    (hk : KnowsTrials R T e p Known) (hu : ∀ j ∈ l, Useful R T e u j) :
    ∃ z ∈ Known, R u z ∧ ∃ j, T (e j).1 (e j).2 z := by
  obtain ⟨i,y,hs,row⟩ := useful_sample palette hall l hl hpos hlarge hu
  obtain ⟨h,x,d,rect,known⟩ := hk i y hs
  obtain ⟨r,s,hr⟩ := rect.hit row
  obtain ⟨f,_,he⟩ := hs
  refine ⟨d r s,known r s,hr,f s,?_⟩
  rw [he s]
  exact (rect.1 r s).2.1

theorem useful_hit (palette : List I) (hall : ∀ i, i ∈ palette)
    (hpos : 0 < n) (hlarge : palette.length * p ≤ n)
    (hk : KnowsTrials R T e p Known)
    (hu : ∀ j, Useful R T e u j) :
    ∃ z ∈ Known, R u z ∧ ∃ j, T (e j).1 (e j).2 z :=
  useful_hit_sublist palette hall _ (List.pairwise_lt_finRange n)
    (by simpa only [List.length_finRange] using hpos)
    (by simpa only [List.length_finRange] using hlarge)
    hk (fun j _ => hu j)

end Seese
