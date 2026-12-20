module

public import Seese.MSO
public import Seese.Minima

/-! The two unary marks of Lemma 20 in the MSO language of a matrix. -/

@[expose] public section

namespace Seese

/-- An increasing rule will use the free element variable for the candidate
    and the free set variable named none for the previously taken elements. -/
abbrev RuleFormula (L : Type) := MSO Unit (Option L)

/-- A family of sets indexed by the rows. The index is false and the
    proposed member is true. -/
abbrev SetFormula (L : Type) := MSO Bool L

variable {L : Type}

def RuleFormula.eval (p : RuleFormula L) (M : RowMatrix) (s : L → Set M.B)
    (x : M.B) (A : Set M.B) : Prop :=
  p.holds M (fun _ => x) (bindOne A s)

def SetFormula.eval (f : SetFormula L) (M : RowMatrix) (s : L → Set M.B)
    (i : M.B) : Set M.B :=
  {x | f.holds M (fun b => if b then x else i) s}

namespace RuleFormula

/-- Under the two new marks and the previously taken set, test membership
    in the original family. -/
def inSet {V : Type} (f : SetFormula L) (i x : V) :
    MSO V (Option (Option (Option L))) :=
  .rename f (fun b => if b then x else i) (fun l => some (some (some l)))

private theorem inSet_holds {V : Type} (f : SetFormula L) (i x : V) (M : RowMatrix)
    (s : L → Set M.B) (A D N : Set M.B) (v : V → M.B) :
    (inSet f i x).holds M v (bindOne A (bindOne D (bindOne N s))) ↔
      v x ∈ SetFormula.eval f M s (v i) := by
  change f.holds M (fun b => v (if b then x else i)) s ↔
    f.holds M (fun b => if b then v x else v i) s
  simp [apply_ite]

/-- At the time we take x, does x start the marked set indexed by i? -/
def begins {V : Type} (f : SetFormula L) (i x : V) :
    MSO V (Option (Option (Option L))) :=
  .conj (.mem i (some (some none)))
    (.conj (inSet f i x)
      (.all (.imp (inSet f (some i) none) (.neg (.mem none none)))))

private theorem begins_holds {V : Type} (f : SetFormula L) (i x : V) (M : RowMatrix)
    (s : L → Set M.B) (A D N : Set M.B) (v : V → M.B) :
    (begins f i x).holds M v (bindOne A (bindOne D (bindOne N s))) ↔
      v i ∈ N ∧ StartsNow (SetFormula.eval f M s (v i)) (v x) A := by
  simp only [begins, MSO.holds, MSO.all_holds, MSO.imp_holds, inSet_holds, StartsNow,
    bindOne]

/-- Strengthen the rule using two unary marks. Mark none is the set of
    marked elements, while some none is the set of marked indices. -/
def marked (p : RuleFormula L) (f : SetFormula L) : RuleFormula (Option (Option L)) :=
  .conj (.rename p id (Option.map (fun l => some (some l))))
    (.all (.imp (begins f none (some ()))
      (.conj (.mem (some ()) (some none))
        (.all (.imp (begins f none (some (some ()))) (.eq none (some none)))))))

/-- The semantics of the formula are exactly the rule used in common_minima. -/
theorem marked_eval (p : RuleFormula L) (f : SetFormula L) (M : RowMatrix)
    (s : L → Set M.B) (D N : Set M.B) :
    RuleFormula.eval (marked p f) M (bindOne D (bindOne N s)) =
      markedRule (RuleFormula.eval p M s) (SetFormula.eval f M s) D N := by
  funext x A
  apply propext
  have eq : bindOne A (bindOne D (bindOne N s)) ∘ Option.map (fun l => some (some l)) =
      bindOne A s := by
    funext l
    cases l <;> rfl
  simp only [RuleFormula.eval, marked, markedRule, MSO.holds, MSO.all_holds,
    MSO.imp_holds, begins_holds, eq, and_imp, bindOne]
  rfl

end RuleFormula

end Seese
