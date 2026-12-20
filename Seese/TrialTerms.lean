module

public import Seese.TupleTerms
public import Seese.Useful

/-! Section 8. Every trial of Lemma 21 can be performed by a bounded family
of first-kind terms. We ask for a rectangle at every possible height. This
includes a maximum rectangle and avoids a separate test for maximality. -/

@[expose] public section

namespace Seese
namespace Trial
open Term

variable {K I J : Type} {h p : ℕ}
    {U Y : RowMatrix → Type}
    {R : ∀ M : RowMatrix, (K → M.B) → U M → M.B → Prop}
    {T : ∀ M : RowMatrix, (K → M.B) → Y M → M.B → Prop}
    {dx : ∀ M : RowMatrix, (I → M.B) → U M}
    {dy : ∀ M : RowMatrix, (J → M.B) → Y M}

/-- The fixed parameters and the p column tuples are already known.
The h row tuples and all hp entries must be chosen by the search. -/
abbrev Context (K I J : Type) (h p : ℕ) :=
  (K ⊕ Fin p × J) ⊕ Fin h × (I ⊕ Fin p)

def Check (R : ∀ M : RowMatrix, (K → M.B) → U M → M.B → Prop)
    (T : ∀ M : RowMatrix, (K → M.B) → Y M → M.B → Prop)
    (dx : ∀ M : RowMatrix, (I → M.B) → U M)
    (dy : ∀ M : RowMatrix, (J → M.B) → Y M)
    (h p : ℕ) (M : RowMatrix) (v : Context K I J h p → M.B) : Prop :=
  let w := fun k => v (.inl (.inl k))
  Rectangle (R M w) (T M w)
    (fun s => dy M (fun j => v (.inl (.inr (s,j)))))
    (fun r => dx M (fun i => v (.inr (r,.inl i))))
    (fun r s => v (.inr (r,.inr s)))

theorem check_fo
    (hr : FO.DefTest (fun M (v : K ⊕ I → M.B) => R M (v ∘ Sum.inl) (dx M (v ∘ Sum.inr))))
    (ht : FO.DefTest (fun M (v : K ⊕ J → M.B) => T M (v ∘ Sum.inl) (dy M (v ∘ Sum.inr))))
    (h p : ℕ) : FO.Definable (Check R T dx dy h p) := by
  let row : Fin h → K ⊕ I → Context K I J h p :=
    fun r => Sum.elim (fun k => .inl (.inl k)) (fun i => .inr (r,.inl i))
  let col : Fin p → K ⊕ J → Context K I J h p :=
    fun s => Sum.elim (fun k => .inl (.inl k)) (fun j => .inl (.inr (s,j)))
  let pt : Fin h → Fin p → Context K I J h p := fun r s => .inr (r,.inr s)
  exact FO.Definable.fin_all (n := h) (fun r =>
    FO.Definable.fin_all (n := p) (fun s =>
      (hr.apply (row r) (pt r s)).and ((ht.apply (col s) (pt r s)).and
        ((FO.Definable.fin_all (n := h) fun r' =>
          (FO.Definable.const (r' > r)).imp (hr.apply (row r') (pt r s)).neg).and
          (FO.Definable.fin_all (n := p) fun s' =>
            (FO.Definable.const (s' > s)).imp (ht.apply (col s') (pt r s)).neg)))))

variable [Finite K] [Finite I] [Finite J]

/-- Recover any one feasible rectangle of the specified dimensions. -/
theorem one_height
    (hr : FO.DefTest (fun M (v : K ⊕ I → M.B) => R M (v ∘ Sum.inl) (dx M (v ∘ Sum.inr))))
    (ht : FO.DefTest (fun M (v : K ⊕ J → M.B) => T M (v ∘ Sum.inl) (dy M (v ∘ Sum.inr))))
    (sx : ∀ M, Function.Surjective (dx M)) (h p : ℕ) (l : List Term) :
    ∃ l' : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (w : K → M.B), (∀ k, w k ∈ known l M r a) →
      ∀ (y : Fin p → Y M),
        (∀ s, ∃ t, dy M t = y s ∧ ∀ j, t j ∈ known l M r a) →
        (∃ (x : Fin h → U M) (d : Fin h → Fin p → M.B), Rectangle (R M w) (T M w) y x d) →
        ∃ (x : Fin h → U M) (d : Fin h → Fin p → M.B),
          Rectangle (R M w) (T M w) y x d ∧ ∀ i j, d i j ∈ known l' M r a := by
  obtain ⟨l',hl⟩ := (check_fo (R := R) (T := T) (dx := dx) (dy := dy) hr ht h p).collect_tuple l
  refine ⟨l',?_⟩
  rintro M r hinj a w hw y hy ⟨x,d,rect⟩
  let y' := fun s => Classical.choose (hy s)
  let x' := fun i => Classical.choose (sx M (x i))
  have ey : (fun s => dy M (y' s)) = y := funext (fun s => (Classical.choose_spec (hy s)).1)
  have ex : (fun i => dx M (x' i)) = x := funext (fun i => Classical.choose_spec (sx M (x i)))
  let inputs : K ⊕ Fin p × J → M.B := Sum.elim w (fun sj => y' sj.1 sj.2)
  let output : Fin h × (I ⊕ Fin p) → M.B := fun ri => Sum.elim (x' ri.1) (d ri.1) ri.2
  have kin : ∀ i, inputs i ∈ known l M r a := by
    rintro (k | ⟨s,j⟩)
    · exact hw k
    · exact (Classical.choose_spec (hy s)).2 j
  have check : Check R T dx dy h p M (Sum.elim inputs output) := by
    change Rectangle (R M w) (T M w) (fun s => dy M (y' s)) (fun i => dx M (x' i)) d
    rw [ey,ex]
    exact rect
  obtain ⟨o,ho,hknown⟩ := hl M r hinj a inputs kin ⟨output,check⟩
  change Rectangle (R M w) (T M w) (fun s => dy M (y' s))
    (fun i => dx M (fun j => o (i,.inl j))) (fun i s => o (i,.inr s)) at ho
  rw [ey] at ho
  exact ⟨_,_,ho,fun i s => hknown (i,.inr s)⟩

/-- Combine the lists of terms for finitely many alternatives. -/
theorem gather {A : Type} [Finite A] {P : A → List Term → Prop}
    (h : ∀ i, ∃ l, P i l) :
    ∃ l : List Term, ∀ i, ∃ l', P i l' ∧ ∀ q ∈ l', q ∈ l := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
  let f := fun i => Classical.choose (h i)
  refine ⟨(List.ofFn e.symm).flatMap f,?_⟩
  intro i
  refine ⟨f i,Classical.choose_spec (h i),?_⟩
  intro q hq
  exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨e i,e.symm_apply_apply i⟩,hq⟩

/-- All sufficiently large p work, so we may still increase p for the other
formulas on the finite list of tests. -/
def Ready (C : Set RowMatrix) (R : ∀ M : RowMatrix, (K → M.B) → U M → M.B → Prop)
    (T : ∀ M : RowMatrix, (K → M.B) → Y M → M.B → Prop)
    (available : ∀ M : RowMatrix, Set M.B → Y M → Prop) : Prop :=
  ∃ q : ℕ, ∀ p ≥ q, ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
    ∀ r : M.B → ℕ, Function.Injective r → ∀ (a : M.B) (w : K → M.B),
      (∀ k, w k ∈ known l M r a) → ∀ y : Fin p → Y M,
        (∀ s, available M (known l M r a) (y s)) →
        ∃ (h : ℕ) (x : Fin h → U M) (d : Fin h → Fin p → M.B),
          MaxRectangle (R M w) (T M w) y x d ∧ ∀ i j, d i j ∈ known l' M r a

variable {C : Set RowMatrix}

/-- Shared parameters may be repeated in all of the row and column tuples
when applying square exclusion. We keep them fixed in the actual trials. -/
theorem ready (hC : SquareExclusion C)
    (hr : FO.DefTest (fun M (v : K ⊕ I → M.B) => R M (v ∘ Sum.inl) (dx M (v ∘ Sum.inr))))
    (ht : FO.DefTest (fun M (v : K ⊕ J → M.B) => T M (v ∘ Sum.inl) (dy M (v ∘ Sum.inr))))
    (sx : ∀ M, Function.Surjective (dx M)) (sy' : ∀ M, Function.Surjective (dy M))
    {available : ∀ M : RowMatrix, Set M.B → Y M → Prop}
    (sy : ∀ M S y, available M S y → ∃ t, dy M t = y ∧ ∀ j, t j ∈ S) :
    Ready C R T available := by
  obtain ⟨q,hexcl⟩ := hC.definable hr ht
  refine ⟨q,?_⟩
  intro p hp l
  obtain ⟨l',g⟩ := gather (fun h : Fin p =>
    one_height (R := R) (T := T) (dx := dx) (dy := dy) hr ht sx h.val p l)
  refine ⟨l',?_⟩
  intro M hM r hinj a w hw y hy
  have excl : ¬ HasPattern (R M w) (T M w) p p := by
    intro pat
    obtain ⟨x,y',d,rect⟩ := pat.square hp hp
    let xcode := fun i => Classical.choose (sx M (x i))
    have xe : (fun i => dx M (xcode i)) = x := funext (fun i => Classical.choose_spec (sx M (x i)))
    let yc := fun j => Classical.choose (sy' M (y' j))
    have ye : (fun j => dy M (yc j)) = y' := funext (fun j => Classical.choose_spec (sy' M (y' j)))
    apply hexcl M hM
    refine ⟨fun i => Sum.elim w (xcode i), fun j => Sum.elim w (yc j), d, ?_⟩
    change Rectangle (R M w) (T M w) (fun j => dy M (yc j)) (fun i => dx M (xcode i)) d
    rw [xe,ye]
    exact rect
  obtain ⟨h,x,d,rect⟩ := exists_maxRectangle excl y
  obtain ⟨l₀,find,sub⟩ := g ⟨h,rect.2.1⟩
  obtain ⟨x',d',ok,hk⟩ := find M r hinj a w hw y (fun s => sy _ _ _ (hy s)) ⟨x,d,rect.1⟩
  exact ⟨h,x',d',⟨ok,rect.2⟩,fun i j => known_mono sub M r a (hk i j)⟩

private theorem common_bound {A : Type} [Finite A] (q : A → ℕ) :
    ∃ p : ℕ, 0 < p ∧ ∀ i, q i ≤ p := by
  obtain ⟨_,⟨e⟩⟩ := Finite.exists_equiv_fin A
  have aux : ∀ l : List A, ∃ p : ℕ, 0 < p ∧ ∀ i ∈ l, q i ≤ p := by
    intro l
    induction l with
    | nil => exact ⟨1,by omega,by simp⟩
    | cons i l ih =>
      obtain ⟨p,hp,h⟩ := ih
      refine ⟨max p (q i), by omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      exact Nat.le_trans (h j hj) (by omega)
  obtain ⟨p,hp,h⟩ := aux (List.ofFn e.symm)
  exact ⟨p,hp,fun i => h i (List.mem_ofFn.mpr ⟨e i,e.symm_apply_apply i⟩)⟩

omit [Finite K] in
/-- All samples are handled by a single term list, even if the examples come
from arbitrarily many positions. Each sampled tuple uses known parameters. -/
theorem all_trials {A : Type} [Finite A] {V : RowMatrix → A → Type}
    {tests : ∀ M : RowMatrix, (K → M.B) → ∀ i, V M i → M.B → Prop}
    {allowed : ∀ M : RowMatrix, Set M.B → (Σ i, V M i) → Prop}
    (avail : ∀ i, Ready C R (fun M w => tests M w i)
      (fun M S y => allowed M S ⟨i,y⟩)) :
    ∃ p : ℕ, 0 < p ∧ ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C,
      ∀ r : M.B → ℕ, Function.Injective r → ∀ (a : M.B) (w : K → M.B),
      (∀ k, w k ∈ known l M r a) → ∀ (n : ℕ) (e : Fin n → Σ i, V M i),
        (∀ j, allowed M (known l M r a) (e j)) →
        KnowsTrials (R M w) (tests M w) e p (known l' M r a) := by
  obtain ⟨p,hp,hlarge⟩ := common_bound (fun i => Classical.choose (avail i))
  refine ⟨p,hp,?_⟩
  intro l
  obtain ⟨l',g⟩ := gather (fun i => Classical.choose_spec (avail i) p (hlarge i) l)
  refine ⟨l',?_⟩
  intro M hM r hr a w hw n e he i y sample
  obtain ⟨f,_,heq⟩ := sample
  obtain ⟨l₀,h,sub⟩ := g i
  have hy : ∀ s, allowed M (known l M r a) ⟨i,y s⟩ := by
    intro s
    rw [← heq s]
    exact he _
  obtain ⟨h,x,d,rect,hk⟩ := h M hM r hr a w hw y hy
  exact ⟨h,x,d,rect,fun i j => known_mono sub M r a (hk i j)⟩

end Trial
end Seese
