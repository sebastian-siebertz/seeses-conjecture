module

public import Seese.RuleFormula
public import Seese.Feasibility

/-! Lemma 20. Decode first elements using only quantification over elements and sets. -/

@[expose] public section

namespace Seese

variable {B : Type*} {P : B → Set B → Prop} {A : Set B} {x : B}

def putFirst (P : B → Set B → Prop) (A : Set B) (x y : B) (S : Set B) : Prop :=
  P y S ∧ (y ∈ A → y ≠ x → x ∈ S)

theorem putFirst_increasing (h : Increasing P) (A : Set B) (x : B) :
    Increasing (putFirst P A x) := by
  intro y S T hst hy hP
  exact ⟨h hst hy hP.1, fun h₁ h₂ => hst (hP.2 h₁ h₂)⟩

theorem putFirst_iff [Finite B] (h : Increasing P) :
    x ∈ A ∧ CanContinue (putFirst P A x) ↔ ∃ r, Feasible P r ∧ Starts r A x := by
  rw [← feasibility_iff (putFirst_increasing h A x)]
  constructor
  · rintro ⟨hx, r, hr⟩
    exact ⟨r, ⟨hr.1, fun y => (hr.2 y).1⟩, hx, fun y hy hne => (hr.2 y).2 hy hne⟩
  · rintro ⟨r, hr, hx⟩
    exact ⟨hx.1, r, hr.1, fun y => ⟨hr.2 y, hx.2 y⟩⟩

namespace RuleFormula

variable {L : Type}

/-- Variables false and true are an index i and the proposed first element x.
    The set quantified here represents an arbitrary set of rows already read. -/
def firstTest (p : RuleFormula L) (f : SetFormula L) : SetFormula L :=
  .conj f (.allSet (.imp
    (.ex (.neg (.mem none none)))
    (.ex (.conj (.neg (.mem none none))
      (.conj (.rename p (fun _ => none) id)
        (.imp (.rename f (fun b => if b then none else some false) some)
          (.imp (.neg (.eq none (some true))) (.mem (some true) none))))))))

private theorem bind_none {α β} (x : β) (v : α → β) : bindOne x v none = x := rfl
private theorem bind_some {α β} (x : β) (v : α → β) (a : α) : bindOne x v (some a) = v a := rfl

theorem firstTest_eval (p : RuleFormula L) (f : SetFormula L) (M : RowMatrix)
    (s : L → Set M.B) (i x : M.B) :
    x ∈ SetFormula.eval (firstTest p f) M s i ↔ x ∈ SetFormula.eval f M s i ∧
      CanContinue (putFirst (eval p M s) (SetFormula.eval f M s i) x) := by
  simp only [firstTest, SetFormula.eval, Set.mem_ofPred_eq, MSO.holds, MSO.allSet_holds,
    MSO.imp_holds, bind_none, bind_some, CanContinue, putFirst, eval, Function.comp_def,
    ne_eq, apply_ite, id_eq, ↓reduceIte, Bool.false_eq_true]


/-- Lift an old set formula past two new unary parameters. -/
def liftSets (f : SetFormula L) : SetFormula (Option (Option L)) :=
  f.rename id (fun c => some (some c))

theorem liftSets_eval (f : SetFormula L) (M : RowMatrix) (s : L → Set M.B) (D N : Set M.B) :
    SetFormula.eval (liftSets f) M (bindOne D (bindOne N s)) = SetFormula.eval f M s := rfl

/-- Ask for the first member using the strengthened rule. -/
def answer (p : RuleFormula L) (f : SetFormula L) : SetFormula (Option (Option L)) :=
  firstTest (marked p f) (liftSets f)

/-- A single MSO construction for all the indices. Every surviving order
    witnesses these answers. There is no answer for an empty set. -/
theorem choose (p : RuleFormula L) (f : SetFormula L) (M : RowMatrix)
    (s : L → Set M.B) (inc : Increasing (p.eval M s)) (ok : ∃ r, Feasible (p.eval M s) r) :
    ∃ D N : Set M.B,
      let s' := bindOne D (bindOne N s)
      let P' := (marked p f).eval M s'
      Increasing P' ∧ (∃ r, Feasible P' r) ∧
        ∀ r, Feasible P' r → Feasible (p.eval M s) r ∧
          ∀ i x, x ∈ SetFormula.eval (answer p f) M s' i ↔ Starts r (SetFormula.eval f M s i) x := by
  let : Finite M.B := M.finiteRows
  obtain ⟨D, N, feasible, common⟩ := common_minima _ (SetFormula.eval f M s) ok
  have inc' := markedRule_increasing inc (SetFormula.eval f M s) D N
  refine ⟨D, N, ?_⟩
  dsimp only
  rw [marked_eval]
  refine ⟨inc', feasible, fun r hr => ⟨feasible_of_marked hr, ?_⟩⟩
  intro i x
  rw [answer, firstTest_eval, liftSets_eval, marked_eval, putFirst_iff inc']
  constructor
  · rintro ⟨r', hr', hx⟩
    obtain ⟨y, hy⟩ := common i ⟨x, hx.1⟩
    exact (hx.unique (hy r' hr')).symm ▸ hy r hr
  · exact fun hx => ⟨r, hr, hx⟩

end RuleFormula

end Seese
