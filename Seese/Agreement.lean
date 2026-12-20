module

public import Seese.MatrixLogic

/-! Section 8.2. What can be inferred when the complete answer records agree.

The questions are asked separately for each target. Their answers are the same
only under the collision hypothesis. In particular, an agreement test does not
take the second target as an input.
-/

@[expose] public section

namespace Seese.Collision

variable {M : RowMatrix}

/-- We use bits as indices for the two parts of a set of rows. -/
noncomputable def bit (M : RowMatrix) (y z : M.B) : Bool := by
  classical
  exact decide (M.E y z)

@[simp] theorem bit_one {y z : M.B} : bit M y z = true ↔ M.E y z := by
  classical
  exact decide_eq_true_iff

@[simp] theorem bit_zero {y z : M.B} : bit M y z = false ↔ ¬ M.E y z := by
  classical
  exact decide_eq_false_iff_not

def Agree (M : RowMatrix) (H : Set M.B) (a b : M.B) : Prop :=
  ∀ y ∈ H, bit M y a = bit M y b

def Sep (M : RowMatrix) (F : Set M.B) (a b : M.B) : Set M.B :=
  {y | y ∈ F ∧ bit M y a ≠ bit M y b}

def Side (M : RowMatrix) (F : Set M.B) (c : M.B) (j : Bool) : Set M.B :=
  {y | y ∈ F ∧ bit M y c = j}

/-- A rival with a one somewhere in F where the target has a zero. -/
def Rivals (M : RowMatrix) (F : Set M.B) (a : M.B) : Set M.B :=
  {z | z ∈ M.V ∧ ∃ y ∈ F, bit M y a = false ∧ bit M y z = true}

def Constant (M : RowMatrix) (S : Set M.B) (c : M.B) : Prop :=
  ∃ j : Bool, ∀ y ∈ S, bit M y c = j

/-- K is always taken relative to the original rivals, even when P shrinks. -/
def K (M : RowMatrix) (F : Set M.B) (a z : M.B) : Set M.B :=
  {w | w = z ∨ (w ∈ Rivals M F a ∧ Constant M (Sep M F a w) z)}

/-- Specifying only the properties of the answer used in this argument.
The first qualifying row has these properties. -/
def Earlier {B : Type} (r : B → ℕ) (x : B) (Q : B → Prop) : Option B → Prop
  | none => ¬ ∃ y, r y < r x ∧ Q y
  | some y => r y < r x ∧ Q y

/-- The two searches have the same register contents for this question. -/
def Common {B : Type} (r : B → ℕ) (a b : B) (Q : B → B → Prop)
    (known : Set B) : Prop :=
  ∃ o : Option B, Earlier r a (Q a) o ∧ Earlier r b (Q b) o ∧
    ∀ y, o = some y → y ∈ known

theorem Common.answer {B : Type} {r : B → ℕ} {a b : B} {Q : B → B → Prop}
    {known : Set B} (h : Common r a b Q known)
    (existsOne : (∃ y, r y < r a ∧ Q a y) ∨ ∃ y, r y < r b ∧ Q b y) :
    ∃ y ∈ known, Q a y ∧ Q b y := by
  obtain ⟨o, ha, hb, hk⟩ := h
  cases o with
  | none => exact (existsOne.elim ha hb).elim
  | some y => exact ⟨y, hk y rfl, ha.2, hb.2⟩

/-- Information from the two fixed targets and a row separating them.
This row will never be a parameter of a question. -/
structure Pair (M : RowMatrix) (r : M.B → ℕ) (a b t : M.B) : Prop where
  inj : Function.Injective r
  left : a ∈ M.V
  right : b ∈ M.V
  beforeA : r t < r a
  beforeB : r t < r b
  zero : bit M t a = false
  one : bit M t b = true

variable {r : M.B → ℕ} {a b t c : M.B} {H F known : Set M.B}

theorem Pair.ne (h : Pair M r a b t) : a ≠ b := by
  intro eq
  have wrong := h.zero
  rw [eq, h.one] at wrong
  contradiction

theorem Pair.sep (h : Pair M r a b t) (ht : t ∈ F) : t ∈ Sep M F a b :=
  ⟨ht, by rw [h.zero, h.one]; decide⟩

theorem Pair.rival (h : Pair M r a b t) (ht : t ∈ F) : b ∈ Rivals M F a :=
  ⟨h.right, t, ht, h.zero, h.one⟩

/-- The question is whether an earlier column agrees with the target on H. -/
def Query (M : RowMatrix) (H : Set M.B) (x d : M.B) : Prop :=
  d ∈ M.V ∧ Agree M H x d

/-- A common nonempty answer certifies agreement. A common empty answer
certifies disagreement, because otherwise the earlier target qualifies. -/
theorem Pair.agreement (h : Pair M r a b t) {o : Option M.B}
    (ha : Earlier r a (Query M H a) o) (hb : Earlier r b (Query M H b) o) :
    Agree M H a b ↔ o ≠ none := by
  cases o with
  | none =>
    constructor
    · intro hd _
      rcases Nat.lt_or_gt_of_ne (show r a ≠ r b from fun he => h.ne (h.inj he)) with hab | hba
      · exact hb ⟨a, hab, h.left, fun y hy => (hd y hy).symm⟩
      · exact ha ⟨b, hba, h.right, hd⟩
    · intro hn
      exact (hn rfl).elim
  | some d =>
    exact ⟨fun _ => nofun, fun _ y hy => (ha.2.2 y hy).trans (hb.2.2 y hy).symm⟩

theorem Pair.agree_witness (h : Pair M r a b t)
    (common : Common r a b (Query M H) known) (hd : Agree M H a b) :
    ∃ d ∈ known, d ∈ M.V ∧ Agree M H a d ∧ Agree M H b d := by
  obtain ⟨o, ha, hb, hk⟩ := common
  cases o with
  | none => exact ((h.agreement ha hb).mp hd rfl).elim
  | some d => exact ⟨d, hk d rfl, ha.2.1, ha.2.2, hb.2.2⟩


/-- The extra question once the two agreement tests determine the bit j. -/
def RowQuery (M : RowMatrix) (F : Set M.B) (c : M.B) (j : Bool)
    (x y : M.B) : Prop :=
  y ∈ Side M F c j ∧ bit M y x = !j

/-- Only the questions about the selected column c are required. The search
asks the row question if the agreement test succeeds on exactly one part. -/
structure Compared (M : RowMatrix) (r : M.B → ℕ) (a b : M.B)
    (F known : Set M.B) (c : M.B) : Prop where
  parts : ∀ i, Common r a b (Query M (Side M F c i)) known
  row : ∀ j, Agree M (Side M F c (!j)) a b → ¬ Agree M (Side M F c j) a b →
    Common r a b (RowQuery M F c j) known

theorem agree_other_side {j : Bool} (hc : ∀ y ∈ Sep M F a b, bit M y c = j) :
    Agree M (Side M F c (!j)) a b := by
  intro y hy
  apply Classical.byContradiction
  intro hne
  exact (Bool.not_eq_self j).mp (hy.2.symm.trans (hc y ⟨hy.1, hne⟩))

/-- Witnesses for the two restrictions when the search finds a minimizer. -/
structure Comparison (M : RowMatrix) (F known : Set M.B) (a b c : M.B)
    (j : Bool) (d y : M.B) : Prop where
  knownD : d ∈ known
  column : d ∈ M.V
  left : Agree M (Side M F c (!j)) a d
  right : Agree M (Side M F c (!j)) b d
  knownY : y ∈ known
  onLeft : RowQuery M F c j a y
  onRight : RowQuery M F c j b y

/-- If c does not divide the separating rows, the search succeeds on the
other part. One of the targets qualifies on t for the extra row question. -/
theorem Pair.compare (h : Pair M r a b t) (ht : t ∈ F)
    (questions : Compared M r a b F known c)
    {j : Bool} (hc : ∀ y ∈ Sep M F a b, bit M y c = j) :
    ∃ d y, Comparison M F known a b c j d y := by
  have side : t ∈ Side M F c j := ⟨ht, hc t (h.sep ht)⟩
  have hs : ¬ Agree M (Side M F c j) a b := fun he => (h.sep ht).2 (he t side)
  have ho := agree_other_side hc
  obtain ⟨d, kd, vd, ad, bd⟩ := h.agree_witness (questions.parts (!j)) ho
  have q := questions.row j ho hs
  have yes : (∃ y, r y < r a ∧ RowQuery M F c j a y) ∨
      ∃ y, r y < r b ∧ RowQuery M F c j b y := by
    cases j with
    | false => exact .inr ⟨t, h.beforeB, side, h.one⟩
    | true => exact .inl ⟨t, h.beforeA, side, h.zero⟩
  obtain ⟨y, ky, ay, by'⟩ := q.answer yes
  exact ⟨d, y, kd, vd, ad, bd, ky, ay, by'⟩


theorem Comparison.diff {j : Bool} {d y : M.B}
    (cmp : Comparison M F known a b c j d y) :
    y ∈ Sep M F a c := by
  refine ⟨cmp.onLeft.1.1, ?_⟩
  rw [cmp.onLeft.2, cmp.onLeft.1.2]
  exact (Bool.not_eq_self j).mp

/-- Turning the comparison around. Column c is constant on the rows separating
a and b. We exhibit two different bits of b on rows separating a and c. -/
theorem Pair.reversal (h : Pair M r a b t) (ht : t ∈ F)
    (hr : c ∈ Rivals M F a)
    {j : Bool} (hc : ∀ y ∈ Sep M F a b, bit M y c = j)
    {d y : M.B} (cmp : Comparison M F known a b c j d y) :
    c ∉ K M F a b := by
  have other : ∃ z ∈ Sep M F a c, bit M z b = j := by
    cases j with
    | true =>
      exact ⟨t, ⟨ht, by rw [h.zero, hc t (h.sep ht)]; decide⟩, h.one⟩
    | false =>
      obtain ⟨z, hz, za, zc⟩ := hr.2
      have sub : z ∈ Side M F c (!false) := ⟨hz, zc⟩
      exact ⟨z, ⟨hz, by rw [za, zc]; decide⟩,
        ((cmp.right z sub).trans (cmp.left z sub).symm).trans za⟩
  obtain ⟨z, hz, zb⟩ := other
  have no := (Bool.not_eq_self j).mp
  intro hmem
  rcases hmem with eq | ⟨_, k, hk⟩
  · have cy := cmp.onRight.1.2
    rw [eq] at cy
    exact no (cmp.onRight.2.symm.trans cy)
  · exact no (cmp.onRight.2.symm.trans
      ((hk y cmp.diff).trans ((hk z hz).symm.trans zb)))

end Seese.Collision
