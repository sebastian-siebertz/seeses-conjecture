module

public import Seese.FOCollision
public import Seese.Division
public import Seese.Rival

/-! First-order tests used to divide the separating rows in Section 8.2. -/

@[expose] public section

namespace Seese.Collision

open FO

variable {I : Type} {F P S : ∀ M : RowMatrix, (I → M.B) → Set M.B}

theorem hidden_fo (hf : DefSet F) :
    DefTest (fun M (v : I ⊕ Bool → M.B) =>
      Hidden M (F M (v ∘ Sum.inl)) (v (.inr false), v (.inr true))) :=
  k_fo (hf.reindex Sum.inl) (.inr false) (.inr true)

theorem test_inl_fo (_hf : DefSet F) (i : Bool) :
    DefTest (fun M (v : I ⊕ Unit → M.B) =>
      Test M (F M (v ∘ Sum.inl)) (.inl i) (v (.inr ()))) := by
  exact bit_fo (some (Sum.inr () : I ⊕ Unit)) none i

theorem test_inr_fo (hf : DefSet F) (i : Bool) :
    DefTest (fun M (v : I ⊕ Bool → M.B) =>
      Test M (F M (v ∘ Sum.inl)) (.inr i) (v (.inr false), v (.inr true))) :=
  (agree_fo (side_fo (hf.reindex (some ∘ Sum.inl)) (some (.inr false)) (!i))
    none (some (.inr true))).neg

theorem byRows_fo (hp : DefSet P) (hs : DefSet S) (a : I) :
    DefSet (fun M v => ByRows M (v a) (P M v) (S M v)) :=
  Definable.and hp (agree_fo (hs.reindex some) (some a) none)

theorem byColumn_fo (hf : DefSet F) (hp : DefSet P) (a c : I) (j : Bool) (d y : I) :
    DefSet (fun M v => ByColumn M (F M v) (v a) (P M v) (v c) j (v d) (v y)) :=
  Definable.and hp
    ((agree_fo ((side_fo hf c (!j)).reindex some) none (some d)).and
      (bit_eq_fo (some y) none (some a)))

/-- The order on the pool is just inclusion, so minimization needs only
    first-order quantifiers over its members. -/
theorem minimizer_fo (hf : DefSet F) (a : I) (hp : DefSet P) :
    DefTest (fun M v => Minimizer M (F M v) (v a) (P M v)) := by
  have hF := hf.reindex (some ∘ some)
  have hP := hp.reindex (some ∘ some)
  have hw := hP.inter (k_fo hF (some (some a)) none)
  have hz := hP.inter (k_fo hF (some (some a)) (some none))
  exact Definable.and hp
    ((hP.apply id none).imp ((hw.subset hz).imp (hz.subset hw))).all

/-- All previously chosen rows in a rival search are named parameters. -/
theorem eligible_fo {D : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}
    (hd : DefTest D) (a : I) {n : ℕ} (u : Fin n → I) :
    DefTest (fun M v => Rival.Eligible M (v a) (D M v) (v ∘ u)) :=
  ((hd.apply (some ∘ some) none).and
    ((bit_eq_fo (some none) none (some (some a))).neg.and
      (Definable.fin_all (n := n) (fun j =>
        bit_eq_fo (some (some (u j))) none (some (some a)))))).ex

end Seese.Collision
