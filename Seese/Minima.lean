module

public import Seese.Heights

/-! Lemma 20. Two unary marks suffice to force the first member of every
    nonempty set. Only indices of witness sets are marked. The association
    of a witness with its first member is never part of the input. -/

@[expose] public section

namespace Seese

variable {B I : Type*} {r : B → ℕ} {P : B → Set B → Prop}
    {F : I → Set B} {M : Set B} {w : M → I}

/-- In the order used to choose the witnesses, each marked element starts its
    own witness set and no other marked set. -/
private theorem feasible_witnesses (hr : Feasible P r)
    (hw : ∀ x : M, Starts r (F (w x)) x.val) :
    Feasible (markedRule P F M (Set.range w)) r := by
  refine ⟨hr.1, fun x => ⟨hr.2 x, ?_⟩⟩
  rintro i ⟨a, rfl⟩ ha
  have ea := (hw a).unique ((startsNow_iff hr.1).mp ha)
  refine ⟨ea ▸ a.property, ?_⟩
  rintro j ⟨b, rfl⟩ hb
  have eb := (hw b).unique ((startsNow_iff hr.1).mp hb)
  exact congrArg w (Subtype.ext (eb.trans ea.symm))

/-- Induct in the new order. If a different element could start the witness
    of x, that element would already have to start its own witness. -/
private theorem witnesses_still_first
    (hw : ∀ x : M, Starts r (F (w x)) x.val) {s : B → ℕ}
    (hs : Feasible (markedRule P F M (Set.range w)) s) :
    ∀ x : M, Starts s (F (w x)) x.val := by
  intro x
  induction x using (measure fun z : M => s z.val).wf.induction with
  | h x ih =>
    obtain ⟨y, hy⟩ := exists_starts hs.1 (A := F (w x)) ⟨x.val, (hw x).1⟩
    by_cases eq : y = x.val
    · exact eq ▸ hy
    have earlier := hy.2 _ (hw x).1 (Ne.symm eq)
    obtain ⟨marked, one⟩ := (hs.2 y).2 (w x) ⟨x, rfl⟩ ((startsNow_iff hs.1).mpr hy)
    let z : M := ⟨y, marked⟩
    have own := ih z earlier
    have same := one (w z) ⟨z, rfl⟩ ((startsNow_iff hs.1).mpr own)
    have old := hw z
    rw [same] at old
    exact (eq (old.unique (hw x))).elim

/-- Lemma 20, including the case of empty sets which require no answer.
    We use only the two marks M and N to make the strengthened rule feasible
    and force the same answers in every order satisfying it. -/
theorem common_minima [Finite B] (P : B → Set B → Prop) (F : I → Set B)
    (hP : ∃ r, Feasible P r) :
    ∃ (M : Set B) (N : Set I),
      (∃ r, Feasible (markedRule P F M N) r) ∧
      ∀ i, (F i).Nonempty → ∃ x, ∀ r, Feasible (markedRule P F M N) r → Starts r (F i) x := by
  obtain ⟨r, h, hr, supported, maximal⟩ := Heights.exists_maximal P F hP
  let M := {x | 0 < h x}
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice (fun x : M => supported x.val x.property)
  have first (x : M) : Starts r (F (w x)) x.val := (hw x).1
  refine ⟨M, Set.range w, ⟨r, feasible_witnesses hr first⟩, ?_⟩
  intro i hi
  obtain ⟨x, hx⟩ := exists_starts hr.1 hi
  refine ⟨x, ?_⟩
  intro s hs
  have supported' : Heights.Supported F s h := by
    intro z pos
    let a : M := ⟨z, pos⟩
    exact ⟨w a, witnesses_still_first first hs a, (hw a).2⟩
  obtain ⟨y, hy⟩ := exists_starts hs.1 hi
  by_cases eq : y = x
  · exact eq ▸ hy
  have less := maximal.greatest hr supported hx y hy.1 eq
  have more := maximal.greatest (feasible_of_marked hs) supported' hy x hx.1 (Ne.symm eq)
  exact (Nat.lt_asymm less more).elim

end Seese
