module

public import Seese.FOCalculus
public import Seese.Agreement

/-! The tests in Section 8.2 are first-order with the parameters indicated.
    Each result provides formulas uniformly in the matrix and its assignment. -/

@[expose] public section

namespace Seese.Collision

open FO

variable {I : Type} {F : ∀ M : RowMatrix, (I → M.B) → Set M.B}

theorem bit_fo (y a : I) (j : Bool) :
    Definable (fun M v => bit M (v y) (v a) = j) := by
  cases j
  · exact (Definable.entry y a).neg.congr fun _ _ => bit_zero.symm
  exact (Definable.entry y a).congr fun _ _ => bit_one.symm

theorem bit_eq_fo (y a b : I) :
    Definable (fun M v => bit M (v y) (v a) = bit M (v y) (v b)) := by
  apply ((bit_fo y a true).iff (bit_fo y b true)).congr
  intro M v
  cases bit M (v y) (v a) <;> cases bit M (v y) (v b) <;> simp

theorem agree_fo (hf : DefSet F) (a b : I) :
    Definable (fun M v => Agree M (F M v) (v a) (v b)) :=
  ((hf.apply some none).imp (bit_eq_fo none (some a) (some b))).all

theorem sep_fo (hf : DefSet F) (a b : I) :
    DefSet (fun M v => Sep M (F M v) (v a) (v b)) :=
  Definable.and hf (bit_eq_fo none (some a) (some b)).neg

theorem side_fo (hf : DefSet F) (c : I) (j : Bool) :
    DefSet (fun M v => Side M (F M v) (v c) j) :=
  Definable.and hf (bit_fo none (some c) j)

theorem rivals_fo (hf : DefSet F) (a : I) :
    DefSet (fun M v => Rivals M (F M v) (v a)) :=
  (Definable.col none).and
    ((hf.apply (some ∘ some) none).and
      ((bit_fo none (some (some a)) false).and (bit_fo none (some none) true))).ex

theorem constant_fo (hf : DefSet F) (c : I) :
    Definable (fun M v => Constant M (F M v) (v c)) :=
  Definable.finite_ex (J := Bool)
    (fun j => ((hf.apply some none).imp (bit_fo none (some c) j)).all)

/-- The set K(z) is first-order definable with the two columns a,z
    and the parameters defining F. It does not depend on the current pool. -/
theorem k_fo (hf : DefSet F) (a z : I) :
    DefSet (fun M v => K M (F M v) (v a) (v z)) :=
  (Definable.eq none (some z)).or
    ((rivals_fo hf a).apply some none |>.and
      (constant_fo (sep_fo (hf.reindex some) (some a) none) (some z)))

/-- The agreement question is asked separately for each target a. -/
theorem query_fo (hf : DefSet F) (a : I) :
    DefTest (fun M v => Query M (F M v) (v a)) :=
  (Definable.col none).and (agree_fo (hf.reindex some) (some a) none)

theorem rowQuery_fo (hf : DefSet F) (c : I) (j : Bool) (a : I) :
    DefTest (fun M v => RowQuery M (F M v) (v c) j (v a)) :=
  Definable.and (side_fo hf c j) (bit_fo none (some a) (!j))

end Seese.Collision
