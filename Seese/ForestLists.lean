module

public import Seese.ForestKeys

/-! The sibling comparison for Lemma 14. A child need not itself have a usable
    description. Its subtree always has one, by taking a sink of the list arcs. -/

@[expose] public section

namespace Seese

variable {B κ : Type} {k : ℕ} {S D W : Set B} {A L R : B → B → Prop}

theorem StrictOn.congr (ord : StrictOn D L)
    (e : ∀ x ∈ D, ∀ y ∈ D, R x y ↔ L x y) : StrictOn D R :=
  ⟨fun _ h l => ord.irrefl h ((e _ h _ h).mp l),
    fun _ _ _ a b c l r => (e _ a _ c).mpr
      (ord.trans a b c ((e _ a _ b).mp l) ((e _ b _ c).mp r)),
    fun _ _ a b ne => (ord.total a b ne).imp (e _ a _ b).mpr (e _ b _ a).mpr⟩

/-- Concatenation, with the named set first. -/
def AppendLt (S : Set B) (L R : B → B → Prop) (x y : B) : Prop :=
  (x ∈ S ∧ (y ∉ S ∨ L x y)) ∨ (x ∉ S ∧ y ∉ S ∧ R x y)

theorem append_order (ls : StrictOn S L) (ld : StrictOn D R) (dis : Disjoint D S) :
    StrictOn (S ∪ D) (AppendLt S L R) := by
  have side {x} (hx : x ∈ S ∪ D) (nx : x ∉ S) : x ∈ D := Or.resolve_left hx nx
  have inD {x} (h : x ∈ D) : x ∉ S := Set.disjoint_left.mp dis h
  constructor
  · rintro x hx (⟨sx, n | l⟩ | ⟨nx, _, l⟩)
    · exact n sx
    · exact ls.irrefl sx l
    exact ld.irrefl (side hx nx) l
  · rintro x y z hx hy hz (⟨sx, a⟩ | ⟨nx, ny, l⟩) (⟨sy, b⟩ | ⟨ny', nz, r⟩)
    · refine .inl ⟨sx, ?_⟩
      by_cases sz : z ∈ S
      · exact .inr (ls.trans sx sy sz (a.resolve_left (not_not.mpr sy))
          (b.resolve_left (not_not.mpr sz)))
      exact .inl sz
    · exact .inl ⟨sx, .inl nz⟩
    · exact (ny sy).elim
    exact .inr ⟨nx, nz, ld.trans (side hx nx) (side hy ny) (side hz nz) l r⟩
  · rintro x y (sx | dx) (sy | dy) ne
    · exact (ls.total sx sy ne).imp
        (fun l => .inl ⟨sx, .inr l⟩) (fun l => .inl ⟨sy, .inr l⟩)
    · exact .inl (.inl ⟨sx, .inl (inD dy)⟩)
    · exact .inr (.inl ⟨sy, .inl (inD dx)⟩)
    exact (ld.total dx dy ne).imp
      (fun l => .inr ⟨inD dx, inD dy, l⟩) (fun l => .inr ⟨inD dy, inD dx, l⟩)

namespace Forest

variable {d : B → κ × List B} {c : κ → B → Prop} {p : Fin k → B → B → Prop}
  {e : κ → ℕ}

def Path (S : Set B) (A : B → B → Prop) (a : B) : Set B :=
  S ∪ {x | Proper A x a}

theorem Tree.path_order (tr : Tree D A) (ls : StrictOn S L) (dis : Disjoint D S)
    {a : B} (da : a ∈ D) : StrictOn (Path S A a) (AppendLt S L (Proper A)) :=
  append_order ls (tr.line (z := a) (fun _ hx => hx.1))
    (Set.disjoint_left.mpr fun _ h => Set.disjoint_left.mp dis (tr.left h.1 da))

def Available (D W : Set B) (A : B → B → Prop) (p : Fin k → B → B → Prop) (a x : B) : Prop :=
  x ∈ D ∧ UsesOnly p W x ∧ A a x

/-- A sink exists by minimizing the rank witnessing acyclicity inside a subtree.
    Each listed vertex outside the subtree must be on the path back to the root,
    or in the initially ordered set S. -/
theorem exists_available (tr : Tree D A) (h : Reads D d c p) (g : GoodLists D S d)
    (span : ∀ x ∈ D, ∀ y ∈ D, y ∈ (d x).2 → A x y ∨ A y x)
    {a : B} (da : a ∈ D) : ∃ x, Available D (Path S A a) A p a x := by
  obtain ⟨r, low⟩ := g.acyclic
  obtain ⟨x, ax, least⟩ := lowest r (D := {x | A a x}) ⟨a, tr.refl a⟩
  have dx := tr.right ax da
  refine ⟨x, dx, ?_, ax⟩
  intro i y py
  have mem := (h.listed dx).mp ⟨i, py⟩
  rcases g.entries dx mem with dy | sy
  · have no : ¬ A a y := fun ay => Nat.not_lt_of_ge (least y ay) (low dx dy mem)
    have yx := (span _ dx _ dy mem).resolve_left (fun xy => no (tr.trans ax xy))
    exact .inr ⟨(tr.chain yx ax).resolve_right no, fun e => no (e ▸ tr.refl _)⟩
  exact .inl sy

def Least (D W : Set B) (A : B → B → Prop) (p : Fin k → B → B → Prop)
    (K : B → B → Prop) (a x : B) : Prop :=
  Available D W A p a x ∧ ∀ y, Available D W A p a y → ¬ K y x

def LessAt (D W : Set B) (A : B → B → Prop) (p : Fin k → B → B → Prop)
    (K : B → B → Prop) (a b : B) : Prop :=
  ∃ x y, Least D W A p K a x ∧ Least D W A p K b y ∧ K x y

private theorem less_order [Finite B] (tr : Tree D A) (a : B)
    (keys : StrictOn {x ∈ D | UsesOnly p W x} R)
    (avail : ∀ b ∈ D, Siblings A a b → ∃ x, Available D W A p b x) :
    StrictOn {b ∈ D | Siblings A a b} (LessAt D W A p R) := by
  have good {b x} (l : Least D W A p R b x) : x ∈ {x ∈ D | UsesOnly p W x} :=
    ⟨l.1.1, l.1.2.1⟩
  have uniq {b x y} (l : Least D W A p R b x) (m : Least D W A p R b y) : x = y := by
    by_contra ne
    exact (keys.total (good l) (good m) ne).elim (m.2 x l.1) (l.2 y m.1)
  have pick {b} (db : b ∈ D) (s : Siblings A a b) : ∃ x, Least D W A p R b x := by
    have sub : {x | Available D W A p b x} ⊆ {x ∈ D | UsesOnly p W x} :=
      fun _ h => ⟨h.1, h.2.1⟩
    exact (keys.subset sub).minimum (avail b db s)
  constructor
  · rintro b _ ⟨x, y, l, m, lt⟩
    exact m.2 x l.1 lt
  · rintro b c' d' _ _ _ ⟨x, y, l, m, lt⟩ ⟨y', z, m', n, lt'⟩
    obtain rfl := uniq m m'
    exact ⟨x, z, l, n, keys.trans (good l) (good m) (good n) lt lt'⟩
  · rintro b c' ⟨db, ab⟩ ⟨dc, ac⟩ ne
    obtain ⟨x, l⟩ := pick db ab
    obtain ⟨y, m⟩ := pick dc ac
    have diff : x ≠ y := by
      rintro rfl
      exact ne ((ab.symm.trans ac).separate tr l.1.2.2 m.1.2.2)
    exact (keys.total (good l) (good m) diff).imp
      (fun lt => ⟨x, y, l, m, lt⟩) (fun lt => ⟨y, x, m, l, lt⟩)

def ChildLt (D S : Set B) (A L : B → B → Prop) (e : κ → ℕ) (c : κ → B → Prop)
    (p : Fin k → B → B → Prop) (a b : B) : Prop :=
  LessAt D (Path S A a) A p (KeyLt e c p (AppendLt S L (Proper A))) a b

def FromLists (D S : Set B) (A L : B → B → Prop) (e : κ → ℕ) (c : κ → B → Prop)
    (p : Fin k → B → B → Prop) : B → B → Prop :=
  Traverse A (ChildLt D S A L e c p)

theorem from_lists [Finite B] (tr : Tree D A) (ls : StrictOn S L) (dis : Disjoint D S)
    (h : Reads D d c p) (g : GoodLists D S d) (ec : Function.Injective e)
    (span : ∀ x ∈ D, ∀ y ∈ D, y ∈ (d x).2 → A x y ∨ A y x) :
    StrictOn D (FromLists D S A L e c p) := by
  apply traverse_order tr
  intro a da
  have keys := h.key_order (tr.path_order ls dis da) g.inj ec
  have path {b} (s : Siblings A a b) : Path S A a = Path S A b := by
    ext x
    exact or_congr Iff.rfl (s x)
  apply (less_order tr a keys (fun b db s => by
    rw [path s]
    exact exists_available tr h g span db)).congr
  intro b hb c' _
  unfold ChildLt
  rw [path hb.2]

end Forest
end Seese
