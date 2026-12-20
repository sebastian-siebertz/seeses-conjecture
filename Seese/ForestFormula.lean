module

public import Seese.ForestLogic
public import Seese.ForestLists

/-! All comparisons in the traversal can be made in a single MSO formula. -/

@[expose] public section

namespace Seese.Forest

variable {L I κ : Type} {k : ℕ} {S D : Pred L} {A R T : Rel L}
  {c : κ → Pred L} {p : Fin k → Rel L}

theorem Binary.proper (a : Binary A) : Binary (fun G s => Proper (A G s)) :=
  fun _ x y => (a x y).and (Def.eq L x y).neg

theorem Binary.siblings (a : Binary A) : Binary (fun G s => Siblings (A G s)) :=
  fun _ x y => ((a.proper none (some x)).iff (a.proper none (some y))).all

theorem Binary.traverse (a : Binary A) (r : Binary R) :
    Binary (fun G s => Traverse (A G s) (R G s)) := by
  intro I x y
  exact (a.proper x y).or ((a (some none) (some (some x))).and
    ((a none (some (some y))).and ((a.siblings (some none) none).and
      (r (some none) none)))).ex.ex

theorem Binary.append (u : Unary S) (r : Binary R) (t : Binary T) :
    Binary (fun G s => AppendLt (S G s) (R G s) (T G s)) :=
  fun _ x y => ((u x).and ((u y).neg.or (r x y))).or
    ((u x).neg.and ((u y).neg.and (t x y)))

theorem Binary.has (hp : ∀ i, Binary (p i)) (i : Fin k) :
    Unary (fun G s => {x | Has (fun j => p j G s) i x}) :=
  fun _ x => (hp i (some x) none).ex

theorem Binary.shorter (hp : ∀ i, Binary (p i)) :
    Binary (fun G s => Shorter (fun i => p i G s)) := by
  intro I x y
  exact Def.finite_ex fun i => ((Binary.has hp i) x).neg.and ((Binary.has hp i) y)

theorem Binary.same (hp : ∀ i, Binary (p i)) (i : Fin k) :
    Binary (fun G s => Same (fun j => p j G s) i) :=
  fun _ x y => ((hp i (some x) none).iff (hp i (some y) none)).all

theorem Binary.earlier (hp : ∀ i, Binary (p i)) (r : Binary R) :
    Binary (fun G s => Earlier (fun i => p i G s) (R G s)) := by
  intro I x y
  exact Def.finite_ex fun i =>
    (Def.finite_all fun j => (Def.const L I (j < i)).imp (Binary.same hp j x y)).and
      ((hp i (some (some x)) (some none)).and
      ((hp i (some (some y)) none).and (r (some none) none))).ex.ex

theorem Binary.key [Finite κ] (e : κ → ℕ) (hc : ∀ i, Unary (c i))
    (hp : ∀ i, Binary (p i)) (r : Binary R) :
    Binary (fun G s => KeyLt e (fun i x => x ∈ c i G s) (fun i => p i G s) (R G s)) := by
  intro I x y
  exact Def.finite_ex fun i => Def.finite_ex fun j =>
    (hc i x).and ((hc j y).and ((Def.const L I (e i < e j)).or
      ((Def.const L I (i = j)).and ((Binary.shorter hp x y).or
        ((Binary.shorter hp y x).neg.and (Binary.earlier hp r x y))))))

theorem Def.available (u : Unary D) (v : Unary S) (a : Binary A)
    (hp : ∀ i, Binary (p i)) (b w x : I) :
    Def (fun G s z => Available (D G s) (Path (S G s) (A G s) (z b))
      (A G s) (fun i => p i G s) (z w) (z x)) := by
  exact (u x).and ((Def.finite_all fun i => ((hp i (some x) none).imp
    ((v none).or (a.proper none (some b)))).all).and (a w x))

theorem Def.least (u : Unary D) (v : Unary S) (a : Binary A) (r : Binary R)
    (hp : ∀ i, Binary (p i)) (b w x : I) :
    Def (fun G s z => Least (D G s) (Path (S G s) (A G s) (z b))
      (A G s) (fun i => p i G s) (R G s) (z w) (z x)) := by
  exact (Def.available u v a hp b w x).and
    ((Def.available u v a hp (some b) (some w) none).imp (r none (some x)).neg).all

theorem Binary.children [Finite κ] (e : κ → ℕ) (u : Unary D) (v : Unary S)
    (a : Binary A) (r : Binary R) (hc : ∀ i, Unary (c i)) (hp : ∀ i, Binary (p i)) :
    Binary (fun G s => ChildLt (D G s) (S G s) (A G s) (R G s) e
      (fun i x => x ∈ c i G s) (fun i => p i G s)) := by
  intro I x y
  have cmp := Binary.key e hc hp (Binary.append v r a.proper)
  exact ((Def.least u v a cmp hp (some (some x)) (some (some x)) (some none)).and
    ((Def.least u v a cmp hp (some (some x)) (some (some y)) none).and
      (cmp (some none) none))).ex.ex

theorem Binary.fromLists [Finite κ] (e : κ → ℕ) (u : Unary D) (v : Unary S)
    (a : Binary A) (r : Binary R) (hc : ∀ i, Unary (c i)) (hp : ∀ i, Binary (p i)) :
    Binary (fun G s => FromLists (D G s) (S G s) (A G s) (R G s) e
      (fun i x => x ∈ c i G s) (fun i => p i G s)) :=
  a.traverse (Binary.children e u v a r hc hp)

end Seese.Forest
