module

public import Seese.Agreement
public import Seese.Progress

/-! Section 8.2. One division of the rows separating the two targets.

The search cannot refer to b. It tries the tests for all pools it can specify
from its previous registers. The proof follows pools containing b and shows
that each restriction gives a useful example for the same hidden set K(b).
-/
@[expose] public section

namespace Seese.Collision

variable {M : RowMatrix} {F known P : Set M.B} {r : M.B → ℕ}
    {a b c d t y : M.B} {j : Bool}

def Minimizer (M : RowMatrix) (F : Set M.B) (a : M.B) (P : Set M.B) (z : M.B) : Prop :=
  z ∈ P ∧ ∀ w ∈ P, P ∩ K M F a w ⊆ P ∩ K M F a z → P ∩ K M F a z ⊆ P ∩ K M F a w

private theorem minimal_list {B : Type} (P : Set B) (f : B → Set B) (b : B) (hb : b ∈ P)
    (l : List B) : ∃ z ∈ P, f z ⊆ f b ∧ ∀ w ∈ l, w ∈ P → f w ⊆ f z → f z ⊆ f w := by
  induction l with
  | nil => exact ⟨b, hb, Set.Subset.rfl, fun w hw => (List.not_mem_nil hw).elim⟩
  | cons c cs ih =>
    obtain ⟨z, hz, sub, hmin⟩ := ih
    by_cases h : c ∈ P ∧ f c ⊆ f z
    · refine ⟨c, h.1, h.2.trans sub, ?_⟩
      intro w hw wp ws
      rcases List.mem_cons.mp hw with rfl | inTail
      · exact Set.Subset.rfl
      · exact h.2.trans (hmin w inTail wp (ws.trans h.2))
    · refine ⟨z, hz, sub, ?_⟩
      intro w hw wp ws
      rcases List.mem_cons.mp hw with rfl | inTail
      · exact (h ⟨wp, ws⟩).elim
      · exact hmin w inTail wp ws

/-- Starting with b, descend to an inclusion-minimal set. -/
theorem exists_minimizer (F : Set M.B) (a : M.B) (hb : b ∈ P) :
    ∃ z, Minimizer M F a P z ∧ z ∈ K M F a b := by
  obtain ⟨e⟩ := M.finiteRows
  obtain ⟨z, hz, hs, hmin⟩ := minimal_list P (fun z => P ∩ K M F a z) b hb (List.ofFn e.symm)
  exact ⟨z, ⟨hz, fun w => hmin w (List.mem_ofFn.mpr ⟨e w, e.symm_apply_apply w⟩)⟩,
    (hs (show z ∈ P ∩ K M F a z from ⟨hz, .inl rfl⟩)).2⟩

/-- The two ways of restricting P. -/
def ByRows (M : RowMatrix) (a : M.B) (P S : Set M.B) : Set M.B :=
  {z | z ∈ P ∧ Agree M S a z}

def ByColumn (M : RowMatrix) (F : Set M.B) (a : M.B) (P : Set M.B)
    (c : M.B) (j : Bool) (d y : M.B) : Set M.B :=
  {z | z ∈ P ∧ Agree M (Side M F c (!j)) z d ∧ bit M y z = bit M y a}

/-- A pool described by i restrictions with parameters from the registers
available in their respective rounds. No occurrence of the second target. -/
inductive Pool (M : RowMatrix) (F : Set M.B) (a : M.B) (A : ℕ → Set M.B) :
    ℕ → Set M.B → Prop where
  | start : Pool M F a A 0 (Rivals M F a)
  | rows {i P S} : Pool M F a A i P → S ⊆ A (i+1) →
      Pool M F a A (i+1) (ByRows M a P S)
  | col {i P c d y} (j : Bool) : Pool M F a A i P →
      c ∈ A (i+1) → d ∈ A (i+1) → y ∈ A (i+1) →
      Pool M F a A (i+1) (ByColumn M F a P c j d y)

theorem Pool.sub {A : ℕ → Set M.B} {i : ℕ} (h : Pool M F a A i P) :
    P ⊆ Rivals M F a := by
  induction h with
  | start => exact Set.Subset.rfl
  | rows _ _ ih => exact fun _ hw => ih hw.1
  | col _ _ _ _ _ ih => exact fun _ hw => ih hw.1

/-- Four tests, two for the bit ruled out on a single row and two for
disagreement with d on the specified side of c. -/
def Params (M : RowMatrix) : Bool ⊕ Bool → Type
  | .inl _ => M.B
  | .inr _ => M.B × M.B

def Test (M : RowMatrix) (F : Set M.B) : ∀ i, Params M i → M.B → Prop
  | .inl i, y, z => bit M y z = i
  | .inr i, cd, z => ¬ Agree M (Side M F cd.1 (!i)) z cd.2

def Available (M : RowMatrix) (known : Set M.B) : (Σ i, Params M i) → Prop
  | ⟨.inl _, y⟩ => y ∈ known
  | ⟨.inr _, cd⟩ => cd.1 ∈ known ∧ cd.2 ∈ known

def Hidden (M : RowMatrix) (F : Set M.B) (u : M.B × M.B) (z : M.B) : Prop :=
  z ∈ K M F u.1 u.2

theorem rows_progress (hb : b ∈ P) (hs : Agree M known a b) {S : Set M.B}
    (ks : S ⊆ known) (sep : ∀ z, Minimizer M F a P z → ¬ Agree M S a z) :
    b ∈ ByRows M a P S ∧
    Progress (Hidden M F (a,b)) (Test M F) (Available M known) P (ByRows M a P S) := by
  obtain ⟨z, hz, hK⟩ := exists_minimizer F a hb
  obtain ⟨y, hy⟩ := Classical.not_forall.mp (sep z hz)
  obtain ⟨ys, yz⟩ := Classical.not_imp.mp hy
  refine ⟨⟨hb, fun x hx => hs x (ks hx)⟩, fun _ hw => hw.1,
    ⟨.inl (bit M y z), y⟩, ks ys, ?_, z, hz.1, hK, rfl⟩
  intro w hw bad
  exact yz ((hw.2 y ys).trans bad)


/-- In the minimizer branch, the new pool is contained in the old P ∩ K(c). -/
theorem Comparison.reduction (cmp : Comparison M F known a b c j d y)
    (sub : P ⊆ Rivals M F a) :
    ByColumn M F a P c j d y ⊆ P ∩ K M F a c := by
  intro w hw
  refine ⟨hw.1, .inr ⟨sub hw.1, j, ?_⟩⟩
  intro x hx
  apply Classical.byContradiction
  intro wrong
  have side : x ∈ Side M F c (!j) := ⟨hx.1, Bool.eq_not_of_ne wrong⟩
  exact hx.2 ((cmp.left x side).trans (hw.2.1 x side).symm)

/-- The minimizer c itself is lost. If we kept all of P ∩ K(b), the
minimality test for c would force us to keep c. -/
theorem Comparison.removes (cmp : Comparison M F known a b c j d y)
    (hb : b ∈ P) (sub : P ⊆ Rivals M F a) (hc : Minimizer M F a P c) :
    ∃ z ∈ P, z ∈ K M F a b ∧ z ∉ ByColumn M F a P c j d y := by
  apply Classical.byContradiction
  intro hn
  have keep : P ∩ K M F a b ⊆ ByColumn M F a P c j d y := by
    intro w hw
    exact Classical.byContradiction fun bad => hn ⟨w, hw.1, hw.2, bad⟩
  have small := hc.2 b hb (keep.trans (cmp.reduction sub))
  have kept := keep (small (show c ∈ P ∩ K M F a c from ⟨hc.1, .inl rfl⟩))
  exact cmp.diff.2 kept.2.2.symm

theorem Comparison.progress (cmp : Comparison M F known a b c j d y)
    (hb : b ∈ P) (sub : P ⊆ Rivals M F a) (hc : Minimizer M F a P c) (kc : c ∈ known) :
    b ∈ ByColumn M F a P c j d y ∧
    Progress (Hidden M F (a,b)) (Test M F) (Available M known) P
      (ByColumn M F a P c j d y) := by
  obtain ⟨z, zp, zk, gone⟩ := cmp.removes hb sub hc
  refine ⟨⟨hb, cmp.right, cmp.onRight.2.trans cmp.onLeft.2.symm⟩, fun _ hw => hw.1, ?_⟩
  by_cases eq : bit M y z = bit M y a
  · refine ⟨⟨.inr j, (c,d)⟩, ⟨kc, cmp.knownD⟩, ?_, z, zp, zk, ?_⟩
    · exact fun _ hw bad => bad hw.2.1
    · exact fun ag => gone ⟨zp, ag, eq⟩
  · refine ⟨⟨.inl (bit M y z), y⟩, cmp.knownY, ?_, z, zp, zk, rfl⟩
    intro w hw bad
    exact eq ((show bit M y w = bit M y z from bad).symm.trans hw.2.2)

/-- The two outcomes of Lemma 22, applied to minimizers. In the first
case we also run the two comparison questions about the column we found. -/
def Round (M : RowMatrix) (r : M.B → ℕ) (a b : M.B) (F P known : Set M.B) : Prop :=
  (∃ c ∈ known, Minimizer M F a P c ∧ Compared M r a b F known c) ∨
  (∃ S ⊆ known, ∀ z, Minimizer M F a P z → ¬ Agree M S a z)

theorem Pair.progress (h : Pair M r a b t) (ht : t ∈ F)
    {A : ℕ → Set M.B} {i : ℕ} (hp : Pool M F a A i P) (hb : b ∈ P)
    (hs : Agree M (A (i+1)) a b)
    (round : Round M r a b F P (A (i+1)))
    (nosplit : ∀ c ∈ A (i+1), c ∈ M.V → Constant M (Sep M F a b) c) :
    ∃ Q, (Pool M F a A (i+1) Q ∧ b ∈ Q) ∧
      Progress (Hidden M F (a,b)) (Test M F) (Available M (A (i+1))) P Q := by
  rcases round with ⟨c, kc, hc, asked⟩ | ⟨S, ks, sep⟩
  · obtain ⟨j, hconst⟩ := nosplit c kc (hp.sub hc.1).1
    obtain ⟨d, y, cmp⟩ := h.compare ht asked hconst
    obtain ⟨bq, step⟩ := cmp.progress hb hp.sub hc kc
    exact ⟨_, ⟨hp.col j kc cmp.knownD cmp.knownY, bq⟩, step⟩
  · obtain ⟨bq, step⟩ := rows_progress hb hs ks sep
    exact ⟨_, ⟨hp.rows ks, bq⟩, step⟩


/-- The calls to bounded search used for a fixed set F. The sets A i
contain the registers available after i restriction rounds. The final set
known also includes the results of the array trials. For the last comparisons
we need only equality of the answers, so we allow the outcomes to be anywhere.
Neither the trial formulas nor their parameter choices refer to b. -/
structure DivisionSearch (M : RowMatrix) (r : M.B → ℕ) (a b : M.B)
    (F known : Set M.B) (p : ℕ) (A : ℕ → Set M.B) : Prop where
  recorded : ∀ i ≤ 4*p, A i ⊆ known
  rounds : ∀ i < 4*p, ∀ P, Pool M F a A i P → Round M r a b F P (A (i+1))
  trials : ∀ e : Fin (4*p) → Σ i, Params M i,
    (∀ j, Available M (A (j.val+1)) (e j)) →
      KnowsTrials (Hidden M F) (Test M F) e p known
  compared : ∀ c ∈ known, c ∈ Rivals M F a → Compared M r a b F Set.univ c

/-- After four times p rounds of restrictions, assuming no column divides
the separating rows, the trials find a member of K(b). -/
theorem Pair.hit (h : Pair M r a b t) (ht : t ∈ F)
    {p : ℕ} (pos : 0 < p) {A : ℕ → Set M.B}
    (calls : DivisionSearch M r a b F known p A)
    (hs : Agree M known a b)
    (nosplit : ∀ c ∈ known, c ∈ M.V → Constant M (Sep M F a b) c) :
    ∃ c ∈ known, c ∈ K M F a b := by
  let colors : List (Bool ⊕ Bool) := [.inl false, .inl true, .inr false, .inr true]
  have hall : ∀ i, i ∈ colors := by
    intro i
    cases i with
    | inl j => cases j <;> decide
    | inr j => cases j <;> decide
  refine progress_hit (R := Hidden M F) (T := Test M F) (u := (a,b))
    (state := fun i P => Pool M F a A i P ∧ b ∈ P)
    (allowed := fun i => Available M (A (i+1)))
    (P := Rivals M F a) (n := 4*p) (p := p) colors hall
    (by omega) (Nat.le_refl _) ⟨.start, h.rival ht⟩ ?_ calls.trials
  intro i hi P hp
  have sub := calls.recorded (i+1) hi
  exact h.progress ht hp.1 hp.2 (fun y hy => hs y (sub hy))
    (calls.rounds i hi P hp.1) (fun c kc => nosplit c (sub kc))

/-- Reversal excludes each possible hit. Thus a known column actually
divides the separating rows in F. -/
theorem Pair.division (h : Pair M r a b t) (ht : t ∈ F)
    {p : ℕ} (pos : 0 < p) {A : ℕ → Set M.B}
    (calls : DivisionSearch M r a b F known p A)
    (hs : Agree M known a b) :
    ∃ c ∈ known, c ∈ M.V ∧ ¬ Constant M (Sep M F a b) c := by
  apply Classical.byContradiction
  intro none
  have nosplit : ∀ c ∈ known, c ∈ M.V → Constant M (Sep M F a b) c :=
    fun c kc vc => Classical.byContradiction fun fails => none ⟨c, kc, vc, fails⟩
  obtain ⟨c, kc, inside⟩ := h.hit ht pos calls hs nosplit
  have hr : c ∈ Rivals M F a := inside.elim (fun eq => eq.symm ▸ h.rival ht) And.left
  obtain ⟨j, hc⟩ := nosplit c kc hr.1
  obtain ⟨_, _, cmp⟩ := h.compare ht (calls.compared c kc hr) hc
  exact h.reversal ht hr hc cmp inside

end Seese.Collision
