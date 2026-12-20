module

public import Seese.ForestOrder

/-! Comparing bounded descriptions. All the tests refer only to the color
    predicates and the binary relations for the individual list positions. -/

@[expose] public section

namespace Seese.Forest

variable {B κ : Type} {k : ℕ} {D W : Set B} {d : B → κ × List B}
  {c : κ → B → Prop} {p : Fin k → B → B → Prop} {L : B → B → Prop} {e : κ → ℕ}

def Reads (D : Set B) (d : B → κ × List B) (c : κ → B → Prop)
    (p : Fin k → B → B → Prop) : Prop :=
  ∀ x ∈ D, (d x).2.length ≤ k ∧ (∀ i, c i x ↔ (d x).1 = i) ∧
    ∀ (i : Fin k) y, p i x y ↔ (d x).2[i.val]? = some y

theorem Reads.listed (h : Reads D d c p) {x y : B} (hx : x ∈ D) :
    (∃ i, p i x y) ↔ y ∈ (d x).2 := by
  obtain ⟨len, _, entry⟩ := h x hx
  constructor
  · rintro ⟨i, hi⟩
    exact List.mem_of_getElem? ((entry i _).mp hi)
  intro hy
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨⟨i, Nat.lt_of_lt_of_le lt len⟩, (entry _ _).mpr hi⟩

theorem Reads.unique (h : Reads D d c p) {x y z : B} {i : Fin k} (hx : x ∈ D)
    (hy : p i x y) (hz : p i x z) : y = z :=
  Option.some.inj ((((h _ hx).2.2 i y).mp hy).symm.trans (((h _ hx).2.2 i z).mp hz))

def Has (p : Fin k → B → B → Prop) (i : Fin k) (x : B) : Prop := ∃ y, p i x y

theorem Reads.has (h : Reads D d c p) {x : B} (hx : x ∈ D) (i : Fin k) :
    Has p i x ↔ i.val < (d x).2.length := by
  constructor
  · rintro ⟨y, hy⟩
    exact (List.getElem?_eq_some_iff.mp (((h _ hx).2.2 i y).mp hy)).choose
  intro hi
  exact ⟨_, ((h _ hx).2.2 i _).mpr (List.getElem?_eq_getElem hi)⟩

def Shorter (p : Fin k → B → B → Prop) (x y : B) : Prop :=
  ∃ i, ¬ Has p i x ∧ Has p i y

theorem Reads.shorter (h : Reads D d c p) {x y : B} (hx : x ∈ D) (hy : y ∈ D) :
    Shorter p x y ↔ (d x).2.length < (d y).2.length := by
  constructor
  · rintro ⟨i, nx, ey⟩
    exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt (fun l => nx ((h.has hx _).mpr l)))
      ((h.has hy i).mp ey)
  intro lt
  let i : Fin k := ⟨_, Nat.lt_of_lt_of_le lt (h _ hy).1⟩
  exact ⟨i, fun hi => Nat.lt_irrefl _ ((h.has hx i).mp hi), (h.has hy i).mpr lt⟩

def Same (p : Fin k → B → B → Prop) (i : Fin k) (x y : B) : Prop :=
  ∀ z, p i x z ↔ p i y z

def Earlier (p : Fin k → B → B → Prop) (L : B → B → Prop) (x y : B) : Prop :=
  ∃ i, (∀ j, j < i → Same p j x y) ∧ ∃ a b, p i x a ∧ p i y b ∧ L a b

def KeyLt (e : κ → ℕ) (c : κ → B → Prop) (p : Fin k → B → B → Prop)
    (L : B → B → Prop) (x y : B) : Prop :=
  ∃ i j, c i x ∧ c j y ∧
    (e i < e j ∨ i = j ∧ (Shorter p x y ∨ ¬ Shorter p y x ∧ Earlier p L x y))

theorem Reads.key (h : Reads D d c p) {x y : B} (hx : x ∈ D) (hy : y ∈ D)
    (e : κ → ℕ) (L : B → B → Prop) :
    KeyLt e c p L x y ↔ e (d x).1 < e (d y).1 ∨ (d x).1 = (d y).1 ∧
      ((d x).2.length < (d y).2.length ∨ (d x).2.length ≤ (d y).2.length ∧ Earlier p L x y) := by
  simp only [KeyLt, (h _ hx).2.1, (h _ hy).2.1, h.shorter hx hy,
    h.shorter hy hx, not_lt]
  constructor
  · rintro ⟨i, j, rfl, rfl, good⟩
    exact good
  exact fun good => ⟨_, _, rfl, rfl, good⟩

def UsesOnly (p : Fin k → B → B → Prop) (W : Set B) (x : B) : Prop :=
  ∀ i y, p i x y → y ∈ W

theorem Reads.earlier_trans (h : Reads D d c p) (ord : StrictOn W L)
    {x y z : B} (hy : y ∈ D) (xw : UsesOnly p W x) (yw : UsesOnly p W y)
    (zw : UsesOnly p W z) (xy : Earlier p L x y) (yz : Earlier p L y z) : Earlier p L x z := by
  obtain ⟨i, ix, a, b, pa, pb, ab⟩ := xy
  obtain ⟨j, jy, b', c', pb', pc, bc⟩ := yz
  rcases lt_trichotomy i j with ij | rfl | ji
  · exact ⟨i, fun l il u => (ix l il u).trans (jy l (lt_trans il ij) u),
      a, b, pa, (jy _ ij b).mp pb, ab⟩
  · obtain rfl := h.unique hy pb pb'
    exact ⟨i, fun l il u => (ix l il u).trans (jy l il u), a, c', pa, pc,
      ord.trans (xw _ _ pa) (yw _ _ pb) (zw _ _ pc) ab bc⟩
  exact ⟨j, fun l jl u => (ix l (lt_trans jl ji) u).trans (jy l jl u),
    b', c', (ix _ ji b').mpr pb', pc, bc⟩

theorem Reads.earlier_total (h : Reads D d c p) (ord : StrictOn W L)
    {x y : B} (hx : x ∈ D) (hy : y ∈ D) (xw : UsesOnly p W x) (yw : UsesOnly p W y)
    (eq : (d x).2.length = (d y).2.length) (ne : (d x).2 ≠ (d y).2) :
    Earlier p L x y ∨ Earlier p L y x := by
  classical
  have diff : ∃ i : ℕ, (d x).2[i]? ≠ (d y).2[i]? := by
    by_contra no
    exact ne (List.ext_getElem? fun i => by_contra fun e => no ⟨i, e⟩)
  obtain ⟨i, bad, first⟩ := lowest id (D := {i | (d x).2[i]? ≠ (d y).2[i]?}) diff
  change (d x).2[i]? ≠ (d y).2[i]? at bad
  have hi : i < (d x).2.length := by
    by_contra! hle
    exact bad ((List.getElem?_eq_none hle).trans (List.getElem?_eq_none (eq ▸ hle)).symm)
  let a : Fin k := ⟨i, Nat.lt_of_lt_of_le hi (h _ hx).1⟩
  have before (j : Fin k) (hj : j < a) : Same p j x y := by
    intro z
    have same : (d x).2[j.val]? = (d y).2[j.val]? :=
      by_contra (fun neq => Nat.not_lt_of_ge (first j.val neq) hj)
    rw [(h _ hx).2.2, (h _ hy).2.2, same]
  obtain ⟨u, pu⟩ := (h.has hx a).mpr hi
  obtain ⟨v, pv⟩ := (h.has hy a).mpr (eq ▸ hi)
  have uv : u ≠ v := by
    rintro rfl
    exact bad ((((h _ hx).2.2 _ _).mp pu).trans (((h _ hy).2.2 _ _).mp pv).symm)
  rcases ord.total (xw _ _ pu) (yw _ _ pv) uv with lt | lt
  · exact .inl ⟨a, before, u, v, pu, pv, lt⟩
  exact .inr ⟨a, fun j hj z => (before j hj z).symm, v, u, pv, pu, lt⟩


/-- Compare colors first, then lengths, then the earliest differing slot. -/
theorem Reads.key_order (h : Reads D d c p) (ord : StrictOn W L)
    (injective : Set.InjOn d D) (ec : Function.Injective e) :
    StrictOn {x ∈ D | UsesOnly p W x} (KeyLt e c p L) := by
  constructor
  · rintro x ⟨hx, xw⟩ lt
    rcases (h.key hx hx _ _).mp lt with lt | ⟨_, lt | ⟨_, i, _, a, b, pa, pb, ab⟩⟩
    · exact Nat.lt_irrefl _ lt
    · exact Nat.lt_irrefl _ lt
    obtain rfl := h.unique hx pa pb
    exact ord.irrefl (xw _ _ pa) ab
  · rintro x y z ⟨hx, xw⟩ ⟨hy, yw⟩ ⟨hz, zw⟩ xy yz
    rw [h.key hx hy] at xy
    rw [h.key hy hz] at yz
    rw [h.key hx hz]
    rcases xy with lt | ⟨e1, l1⟩
    · rcases yz with lt' | ⟨eq, _⟩
      · exact .inl (Nat.lt_trans lt lt')
      exact .inl (by rw [← eq]; exact lt)
    rcases yz with lt | ⟨e2, l2⟩
    · exact .inl (by rw [e1]; exact lt)
    refine .inr ⟨e1.trans e2, ?_⟩
    rcases l1 with a | ⟨a, l1⟩ <;> rcases l2 with b | ⟨b, l2⟩
    · exact .inl (Nat.lt_trans a b)
    · exact .inl (Nat.lt_of_lt_of_le a b)
    · exact .inl (Nat.lt_of_le_of_lt a b)
    exact .inr ⟨Nat.le_trans a b, h.earlier_trans ord hy xw yw zw l1 l2⟩
  · rintro x y ⟨hx, xw⟩ ⟨hy, yw⟩ ne
    rw [h.key hx hy, h.key hy hx]
    rcases lt_trichotomy (e (d x).1) (e (d y).1) with lt | eq | lt
    · exact .inl (.inl lt)
    case inr.inr => exact .inr (.inl lt)
    have col := ec eq
    rcases lt_trichotomy (d x).2.length (d y).2.length with lt | same | lt
    · exact .inl (.inr ⟨col, .inl lt⟩)
    case inr.inr => exact .inr (.inr ⟨col.symm, .inl lt⟩)
    have diff : (d x).2 ≠ (d y).2 := fun l => ne (injective hx hy (Prod.ext col l))
    rcases h.earlier_total ord hx hy xw yw same diff with lt | lt
    · exact .inl (.inr ⟨col, .inr ⟨same.le, lt⟩⟩)
    exact .inr (.inr ⟨col.symm, .inr ⟨same.ge, lt⟩⟩)

end Seese.Forest
