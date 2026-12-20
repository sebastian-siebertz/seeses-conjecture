module

public import Seese.GridCoordinates

/-! The two ends of a line are connected if they belong to the same sets
that are constant across each marked step. The quantifiers range over the
entire graph, so both endpoints of a step must belong to the grid. -/

@[expose] public section

namespace Seese.Grid

open Match

variable {B L : Type} {t : ℕ} {G : Graph}

abbrev LineMarks (L : Type) := L ⊕ Bool

def line (ψ : GraphFormula L) : GraphFormula (LineMarks L) :=
  let mark : Bool → Option (LineMarks L) := some ∘ Sum.inr
  let u : Option (Option Bool) := some none
  let v : Option (Option Bool) := none
  let allowed := MSO.conj (.mem u (mark false)) (.conj (.mem v (mark false))
    (.conj (.mem u (mark true)) (applyAt ψ u v (some ∘ Sum.inl))))
  let stable := MSO.conj (.imp (.mem u none) (.mem v none)) (.imp (.mem v none) (.mem u none))
  .allSet (.imp (.mem false none) (.imp (.all (.all (.imp allowed stable))) (.mem true none)))

def Closed (R : B → B → Prop) (D A S : Set B) :=
  ∀ u v, (u ∈ D ∧ v ∈ D ∧ u ∈ A ∧ R u v) → (u ∈ S ↔ v ∈ S)

theorem line_iff (ψ : GraphFormula L) (M : RowMatrix) (w : LineMarks L → Set M.B)
    (x y : M.B) : eval (line ψ) M w x y ↔
      ∀ S : Set M.B, x ∈ S → Closed (eval ψ M (w ∘ Sum.inl))
        (w (.inr false)) (w (.inr true)) S → y ∈ S := by
  unfold line eval
  simp only [MSO.allSet_holds,MSO.imp_holds,MSO.all_holds,MSO.holds,applyAt_iff,Closed,
    ← iff_iff_implies_and_implies]
  rfl

def domain (p : Fin t → Fin t → B) : Set B := {x | ∃ i j, p i j = x}

/-- To separate two different lines we can use the set of all points in
the first line. No information about the rest of the graph is needed. -/
theorem row_closed {p : Fin t → Fin t → B} (hp : Distinct p)
    {R : B → B → Prop} {A : Set B}
    (steps : ∀ i j k l, (p i j ∈ A ∧ R (p i j) (p k l)) ↔ i = k ∧ j.val + 1 = l.val)
    (i : Fin t) : Closed R (domain p) A (Set.range (p i)) := by
  rintro _ _ ⟨⟨a,b,rfl⟩,⟨c,d,rfl⟩,edge⟩
  have eq := ((steps a b c d).mp edge).1
  subst c
  constructor
  · rintro ⟨j,hj⟩
    rw [← (hp _ _ _ _ hj).1]
    exact ⟨d,rfl⟩
  rintro ⟨j,hj⟩
  rw [← (hp _ _ _ _ hj).1]
  exact ⟨b,rfl⟩

/-- Each set that is closed under the steps is constant along every line. -/
theorem constant {p : Fin (t+1) → Fin (t+1) → B}
    {R : B → B → Prop} {A S : Set B}
    (steps : ∀ i j k l, (p i j ∈ A ∧ R (p i j) (p k l)) ↔ i = k ∧ j.val + 1 = l.val)
    (hS : Closed R (domain p) A S) (i j : Fin (t+1)) :
    p i 0 ∈ S ↔ p i j ∈ S := by
  induction j using Fin.induction with
  | zero => rfl
  | succ a ih =>
    have edge := (steps i a.castSucc i a.succ).mpr ⟨rfl,rfl⟩
    exact ih.trans (hS _ _ ⟨⟨i,a.castSucc,rfl⟩,⟨i,a.succ,rfl⟩,edge⟩)

theorem same_line {p : Fin (t+1) → Fin (t+1) → G.B} (hp : Distinct p)
    {ψ : GraphFormula L} (h : Steps ψ G p) :
    ∃ w : LineMarks L → Set G.B, ∀ i j k l,
      GraphFormula.eval (line ψ) G w (p i j) (p k l) ↔ i = k := by
  obtain ⟨s,A,steps⟩ := h
  let w := Sum.elim s (fun b : Bool => if b then A else domain p)
  refine ⟨w,?_⟩
  intro i j k l
  refine (line_iff ψ G.asMatrix w _ _).trans ?_
  change (∀ S : Set G.B, p i j ∈ S →
    Closed (GraphFormula.eval ψ G s) (domain p) A S → p k l ∈ S) ↔ _
  constructor
  · intro test
    obtain ⟨a,ha⟩ := test (Set.range (p i)) ⟨j,rfl⟩ (row_closed hp steps i)
    exact (hp _ _ _ _ ha).1
  rintro rfl S hj hS
  exact (constant steps hS i l).mp ((constant steps hS i j).mpr hj)

end Seese.Grid
