module

public import Seese.Activation
public import Seese.RuleFormula

/-! The activation rule is given by one formula without any marks. -/

@[expose] public section

namespace Seese.RuleFormula

variable {L : Type}

/-- Check whether y tells the two columns v and w apart. -/
def distinguishes {V : Type} (y v w : V) : MSO V L :=
  .neg (.conj (.imp (.entry y v) (.entry y w)) (.imp (.entry y w) (.entry y v)))

theorem distinguishes_holds {V : Type} (y v w : V) (M : RowMatrix)
    (a : V → M.B) (s : L → Set M.B) :
    (distinguishes y v w).holds M a s ↔ ¬ (M.E (a y) (a v) ↔ M.E (a y) (a w)) := by
  simp only [distinguishes, MSO.holds, MSO.imp_holds, iff_iff_implies_and_implies]

/-- All initial rows must have been read. For every other column we also
    require a distinguishing row among those already read. -/
def activation : RuleFormula L :=
  .imp (.col ())
    (.conj (.all (.imp (.neg (.col none)) (.mem none none)))
      (.all (.imp (.col none) (.imp (.neg (.eq none (some ())))
        (.ex (.conj (.mem none none)
          (distinguishes none (some (some ())) (some none))))))))

theorem activation_eval (M : RowMatrix) (s : L → Set M.B) :
    activation.eval M s = M.rule := by
  funext v A
  apply propext
  simp only [eval, activation, MSO.holds, MSO.imp_holds, MSO.all_holds,
    distinguishes_holds, RowMatrix.rule, bindOne]

end Seese.RuleFormula
