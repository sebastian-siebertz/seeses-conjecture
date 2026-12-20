module

public import Seese.Backward
public import Mathlib.Computability.Partrec

/-! Effective coding of sentences. Each syntax node records the tag of
its constructor, the current number of set variables and two arguments.
An unused argument is zero. This explicit depth lets us substitute a
fixed transduction by primitive recursion on the code. -/

@[expose] public section

namespace Seese
namespace Code

def node (tag n i j : ℕ) := (Nat.pair tag (Nat.pair n (Nat.pair i j))).succ

def tag (z : ℕ) := z.unpair.1
def depth (z : ℕ) := z.unpair.2.unpair.1
def left (z : ℕ) := z.unpair.2.unpair.2.unpair.1
def right (z : ℕ) := z.unpair.2.unpair.2.unpair.2

theorem le_left (z : ℕ) : left z ≤ z :=
  (Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

theorem le_right (z : ℕ) : right z ≤ z :=
  (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

variable {A : Type} [Primcodable A]

theorem node_prim {t d i j : A → ℕ}
    (ht : Primrec t) (hd : Primrec d) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => node (t a) (d a) (i a) (j a)) :=
  Primrec.succ.comp (Primrec₂.natPair.comp ht
    (Primrec₂.natPair.comp hd (Primrec₂.natPair.comp hi hj)))

theorem tag_prim : Primrec tag := Primrec.fst.comp Primrec.unpair

theorem depth_prim : Primrec depth :=
  tag_prim.comp (Primrec.snd.comp Primrec.unpair)

theorem left_prim : Primrec left :=
  depth_prim.comp (Primrec.snd.comp Primrec.unpair)

theorem right_prim : Primrec right :=
  let r := Primrec.snd.comp Primrec.unpair
  r.comp (r.comp r)

/-- Process an arbitrary code from its leaves upward. Both subcalls
involve strictly smaller numbers, even on invalid input. -/
def fold (alg : ℕ × ℕ × ℕ → ℕ) (u : ℕ) : ℕ :=
  match u with
  | 0 => 0
  | z+1 => alg (z,fold alg (left z),fold alg (right z))
termination_by u
decreasing_by
  · exact Nat.lt_succ_of_le (le_left z)
  · exact Nat.lt_succ_of_le (le_right z)

theorem fold_node (alg : ℕ × ℕ × ℕ → ℕ) (t n i j : ℕ) :
    fold alg (node t n i j) =
      alg (Nat.pair t (Nat.pair n (Nat.pair i j)),fold alg i,fold alg j) := by
  rw [node,fold]
  simp only [left,right,Nat.unpair_pair]

private def previous (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

private theorem previous_prim : Primrec₂ previous :=
  Primrec.to₂ (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0))

private def next (alg : ℕ × ℕ × ℕ → ℕ) (l : List ℕ) : ℕ :=
  let z := l.length.pred
  if l.length = 0 then 0 else alg (z,previous l (left z),previous l (right z))

private theorem next_prim {alg : ℕ × ℕ × ℕ → ℕ} (h : Primrec alg) :
    Primrec (next alg) := by
  have z := Primrec.pred.comp (Primrec.list_length (α := ℕ))
  exact Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Primrec.const 0) (h.comp (z.pair ((previous_prim.comp .id (left_prim.comp z)).pair
      (previous_prim.comp .id (right_prim.comp z)))))

theorem fold_prim {alg : ℕ × ℕ × ℕ → ℕ} (h : Primrec alg) : Primrec (fold alg) := by
  have strong : Primrec₂ (fun (_ : Unit) z => fold alg z) := by
    refine Primrec.nat_strong_rec _
      (g := fun _ l => some (next alg l))
      (Primrec.to₂ (Primrec.option_some.comp ((next_prim h).comp Primrec.snd))) ?_
    intro _ n
    cases n with
    | zero => simp [next,fold]
    | succ z =>
      rw [fold]
      simp [next,previous,List.getElem?_map,
        List.getElem?_range (Nat.lt_succ_of_le (le_left z)),
        List.getElem?_range (Nat.lt_succ_of_le (le_right z))]
  exact strong.comp (.const ()) .id

end Code

open Code

/-- De Bruijn indices and subformulas are coded by natural numbers. -/
def PlainMSO.code {m n : ℕ} (φ : PlainMSO m n) : ℕ :=
  match φ with
  | .eq x y => node 0 n x.val y.val
  | .col x => node 1 n x.val 0
  | .entry x y => node 2 n x.val y.val
  | .mem x c => node 3 n x.val c.val
  | .neg ψ => node 4 n ψ.code 0
  | .conj ψ θ => node 5 n ψ.code θ.code
  | .ex ψ => node 6 n ψ.code 0
  | .exSet ψ => node 7 n ψ.code 0

theorem PlainMSO.code_injective {m n : ℕ} : Function.Injective (@PlainMSO.code m n) := by
  intro φ
  induction φ with
  | eq | col | entry | mem =>
    intro ψ
    cases ψ <;> simp [code,node,Nat.pair_eq_pair,Fin.val_inj]
  | neg _ ih | ex _ ih | exSet _ ih =>
    intro ψ
    cases ψ <;> simp [code,node,Nat.pair_eq_pair]
    exact fun h => ih h
  | conj _ _ ih ih' =>
    intro ψ
    cases ψ <;> simp [code,node,Nat.pair_eq_pair]
    exact fun h h' => ⟨ih h,ih' h'⟩

end Seese
