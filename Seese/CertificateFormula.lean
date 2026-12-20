module

public import Seese.BigGraph
public import Seese.PathWitness

/-! Section 9. Two free marks name the output domain and its witnessing
path. The connectivity clause quantifies over all vertex sets. -/

@[expose] public section

namespace Seese.Certificate

open PlainMSO

variable {m n : ℕ}

def impl (p q : PlainMSO m n) : PlainMSO m n := .neg (.conj p (.neg q))
def disj (p q : PlainMSO m n) : PlainMSO m n := .neg (.conj (.neg p) (.neg q))
def all (p : PlainMSO (m+1) n) : PlainMSO m n := .neg (.ex (.neg p))
def allSet (p : PlainMSO m (n+1)) : PlainMSO m n := .neg (.exSet (.neg p))

theorem impl_eval (p q : PlainMSO m n) (G : BigGraph) (v s) :
    (impl p q).holdsBig G v s ↔ (p.holdsBig G v s → q.holdsBig G v s) := by
  simp [impl,holdsBig]

theorem disj_eval (p q : PlainMSO m n) (G : BigGraph) (v s) :
    (disj p q).holdsBig G v s ↔ p.holdsBig G v s ∨ q.holdsBig G v s := by
  simp [disj,holdsBig]
  tauto

theorem all_eval (p : PlainMSO (m+1) n) (G : BigGraph) (v s) :
    (all p).holdsBig G v s ↔ ∀ x, p.holdsBig G (prepend x v) s := by
  simp [all,holdsBig]

theorem allSet_eval (p : PlainMSO m (n+1)) (G : BigGraph) (v s) :
    (allSet p).holdsBig G v s ↔ ∀ A, p.holdsBig G v (prepend A s) := by
  simp [allSet,holdsBig]

def one (x : Fin m) (p : Fin n) : PlainMSO m n :=
  .ex (.conj (.mem 0 p) (.conj (.entry x.succ 0)
    (all (impl (.mem 0 p) (impl (.entry x.succ.succ 0) (.eq 0 1))))))

def two (x : Fin m) (p : Fin n) : PlainMSO m n :=
  .ex (.conj (.mem 0 p) (.ex (.conj (.mem 0 p)
    (.conj (.neg (.eq 1 0)) (.conj (.entry x.succ.succ 1) (.conj (.entry x.succ.succ 0)
      (all (impl (.mem 0 p) (impl (.entry x.succ.succ.succ 0)
        (disj (.eq 0 2) (.eq 0 1)))))))))))

theorem one_eval (x : Fin m) (p : Fin n) (G : BigGraph) (v s) :
    (one x p).holdsBig G v s ↔ OneIn G.E (s p) (v x) := by
  simp only [one,OneIn,holdsBig,impl_eval,all_eval]
  rfl

theorem two_eval (x : Fin m) (p : Fin n) (G : BigGraph) (v s) :
    (two x p).holdsBig G v s ↔ TwoIn G.E (s p) (v x) := by
  simp only [two,TwoIn,holdsBig,impl_eval,disj_eval,all_eval]
  rfl

def connected : PlainMSO m 2 :=
  allSet (all (impl (.mem 0 2) (impl (.mem 0 0)
    (impl (all (impl (.mem 0 2) (impl (.mem 0 0)
      (all (impl (.mem 0 2) (impl (.entry 1 0) (.mem 0 0)))))))
      (all (impl (.mem 0 2) (.mem 0 0)))))))

def degrees : PlainMSO m 2 :=
  .ex (.conj (.mem 0 1) (.ex (.conj (.mem 0 1)
    (.conj (.neg (.eq 1 0)) (.conj (one 1 1) (.conj (one 0 1)
      (all (impl (.mem 0 1) (impl (.neg (.eq 0 2))
        (impl (.neg (.eq 0 1)) (two 0 1)))))))))))

def injects : PlainMSO m 2 :=
  all (impl (.mem 0 0) (all (impl (.mem 0 0) (all (impl (.mem 0 1)
    (impl (.entry 2 0) (impl (.entry 1 0) (.eq 2 1))))))))

def checkPath : PlainMSO m 2 :=
  .conj (all (impl (.mem 0 0) (.neg (.mem 0 1))))
    (.conj connected (.conj degrees (.conj (all (impl (.mem 0 0) (one 0 1))) injects)))

theorem check_eval (G : BigGraph) (v : Fin m → G.B) (s : Fin 2 → Set G.B) :
    checkPath.holdsBig G v s ↔ Cert G.E (s 0) (s 1) := by
  simp only [checkPath,connected,degrees,injects,holdsBig,impl_eval,all_eval,allSet_eval,
    one_eval,two_eval,Cert]
  rfl

end Seese.Certificate
