module

public import Seese.Useful

/-! A bound on the number of registers needed for the output of Lemma 21.
For each signed formula we try all descending sequences of p positions.
The entries of a maximum array may be chosen in any way. -/

@[expose] public section

namespace Seese

variable {I U B : Type} {Y : I → Type} {n p : ℕ}

private theorem length_flatMap_bound {α β : Type} (l : List α) (f : α → List β)
    (b : ℕ) (bound : ∀ a, (f a).length ≤ b) :
    (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := bound a
    omega

/-- Try all maps of positions. We can discard the ones in the wrong order. -/
private def maps (n : ℕ) : (p : ℕ) → List (Fin p → Fin n)
  | 0 => [Fin.elim0]
  | p+1 => (List.finRange n).flatMap fun j =>
      (maps n p).map (fun f => prepend j f)

private theorem maps_length (n p : ℕ) : (maps n p).length ≤ n^p := by
  induction p with
  | zero => simp [maps]
  | succ p ih =>
    rw [maps, Nat.pow_succ, Nat.mul_comm]
    have h := length_flatMap_bound (List.finRange n)
      (fun j => (maps n p).map (fun f => prepend j f)) (n^p)
      (by intro j; rw [List.length_map]; exact ih)
    rw [List.length_finRange] at h
    exact h

private theorem maps_mem (f : Fin p → Fin n) : f ∈ maps n p := by
  induction p with
  | zero =>
    rw [maps, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ p ih =>
    rw [maps, List.mem_flatMap]
    refine ⟨f 0, List.mem_finRange _, List.mem_map.mpr ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp [prepend]

/-- Every point we collect lies in some candidate set and is rejected by an example. -/
def CandidatePoint (R : U → B → Prop) (T : ∀ i, Y i → B → Prop)
    (e : Fin n → Σ i, Y i) (z : B) : Prop :=
  (∃ u, R u z) ∧ ∃ j, Rejects T (e j) z

variable {R : U → B → Prop} {T : ∀ i, Y i → B → Prop}
    {e : Fin n → Σ i, Y i}

private theorem one_trial (excl : ∀ i, ¬ HasPattern R (T i) p p) (e : Fin n → Σ i, Y i)
    (i : I) (f : Fin p → Fin n) :
    ∃ l : List B, l.length ≤ p * p ∧ (∀ z ∈ l, CandidatePoint R T e z) ∧
      ∀ y : Fin p → Y i, (∀ s, e (f s) = ⟨i,y s⟩) →
        ∃ (h : ℕ) (x : Fin h → U) (d : Fin h → Fin p → B),
          MaxRectangle R (T i) y x d ∧ ∀ r s, d r s ∈ l := by
  by_cases h : ∃ y : Fin p → Y i, ∀ s, e (f s) = ⟨i,y s⟩
  · obtain ⟨y,hy⟩ := h
    obtain ⟨h,x,d,rect⟩ := exists_maxRectangle (excl i) y
    let row := fun r => List.ofFn (d r)
    refine ⟨(List.finRange h).flatMap row,?_,?_,?_⟩
    · have hsize := length_flatMap_bound (List.finRange h) row p
        (by intro r; simp [row])
      rw [List.length_finRange] at hsize
      exact Nat.le_trans hsize (Nat.mul_le_mul_right p (Nat.le_of_lt rect.2.1))
    · intro z hz
      obtain ⟨r,_,hz'⟩ := List.mem_flatMap.mp hz
      obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hz'
      refine ⟨⟨x r,(rect.1 r s).1⟩,f s,?_⟩
      rw [hy s]
      exact (rect.1 r s).2.1
    · intro y' hy'
      have eq : y = y' := by
        funext s
        have hs := (hy s).symm.trans (hy' s)
        exact eq_of_heq (Sigma.mk.inj hs).2
      subst y'
      refine ⟨h,x,d,rect,?_⟩
      intro r s
      exact List.mem_flatMap.mpr ⟨r,List.mem_finRange r,List.mem_ofFn.mpr ⟨s,rfl⟩⟩
  · refine ⟨[], Nat.zero_le _, ?_, ?_⟩
    · intro z hz
      exact (List.not_mem_nil hz).elim
    · intro y hy
      exact (h ⟨y,hy⟩).elim

/-- The palette and the number of examples bound the list of points.
No parameter defining the hidden set appears in this statement. -/
theorem exists_trial_list (palette : List I) (hall : ∀ i, i ∈ palette)
    (excl : ∀ i, ¬ HasPattern R (T i) p p) (e : Fin n → Σ i, Y i) :
    ∃ l : List B, l.length ≤ palette.length * (n^p * (p*p)) ∧
      (∀ z ∈ l, CandidatePoint R T e z) ∧ KnowsTrials R T e p {z | z ∈ l} := by
  let trial := fun i f => Classical.choose (one_trial excl e i f)
  have spec := fun i f => Classical.choose_spec (one_trial excl e i f)
  let block := fun i => (maps n p).flatMap (trial i)
  refine ⟨palette.flatMap block,?_,?_,?_⟩
  · apply length_flatMap_bound
    intro i
    exact Nat.le_trans (length_flatMap_bound (maps n p) (trial i) (p*p)
      (fun f => (spec i f).1)) (Nat.mul_le_mul_right _ (maps_length n p))
  · intro z hz
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
    obtain ⟨f,_,hf⟩ := List.mem_flatMap.mp hi
    exact (spec i f).2.1 z hf
  · rintro i y ⟨f,_,he⟩
    obtain ⟨h,x,d,hmax,hmem⟩ := (spec i f).2.2 y he
    refine ⟨h,x,d,hmax,?_⟩
    intro r s
    exact List.mem_flatMap.mpr ⟨i,hall i,List.mem_flatMap.mpr ⟨f,maps_mem f,hmem r s⟩⟩

/-- The selected list works simultaneously for every unknown parameter tuple u,
including every choice of a subsequence of useful examples. -/
theorem bounded_hit_list (palette : List I) (hall : ∀ i, i ∈ palette)
    (excl : ∀ i, ¬ HasPattern R (T i) p p) (e : Fin n → Σ i, Y i) :
    ∃ l : List B, l.length ≤ palette.length * (n^p * (p*p)) ∧
      (∀ z ∈ l, CandidatePoint R T e z) ∧
      ∀ (u : U) (s : List (Fin n)), s.Pairwise (· < ·) → 0 < s.length →
        palette.length * p ≤ s.length → (∀ j ∈ s, Useful R T e u j) →
        ∃ z ∈ l, R u z ∧ ∃ j, Rejects T (e j) z := by
  obtain ⟨l,hsize,hpts,hk⟩ := exists_trial_list palette hall excl e
  exact ⟨l,hsize,hpts,fun _ s hs hpos hlarge hu =>
    useful_hit_sublist palette hall s hs hpos hlarge hk hu⟩

end Seese
