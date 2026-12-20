module

public import Seese.RankParity

/-! A graph on D is represented by pairs (u, Au) of binary vectors.
    Each local complementation acts independently on the two bits at
    every vertex. Thus a fixed number of marks describes the whole change. -/

@[expose] public section

namespace Seese.VertexCode

abbrev Bits := Prop × Prop

variable {B : Type} {D : Set B} {R : B → B → Prop} {v : B}

/-- Image vectors under the adjacency matrix restricted to D. -/
def Valid (R : B → B → Prop) (D : Set B) (a : B → Bits) : Prop :=
  ∀ x ∈ D, (a x).2 ↔ imageBit R D (fun y => (a y).1) x

def applyAt (t : B → Bits → Bits) (a : B → Bits) (x : B) : Bits := t x (a x)

/-- Add the second bit to the first at v, and the first bit to the second
    at each neighbor of v. -/
def step (R : B → B → Prop) (v x : B) (p : Bits) : Bits :=
  (¬ (p.1 ↔ (x = v ∧ p.2)), ¬ (p.2 ↔ (R v x ∧ p.1)))

theorem step_involutive (irr : ∀ x, ¬ R x x) (v : B) (a : B → Bits) :
    applyAt (step R v) (applyAt (step R v) a) = a := by
  funext x
  have := irr v
  apply Prod.ext <;> apply propext <;> simp only [applyAt,step] <;> grind

theorem flip_involutive (irr : ∀ x, ¬ R x x) (v : B) :
    Graph.complementAt (Graph.complementAt R v) v = R := by
  funext x y
  have := irr v
  apply propext
  unfold Graph.complementAt
  grind

theorem same_step (irr : ∀ x, ¬ R x x) (v : B) :
    step (Graph.complementAt R v) v = step R v := by
  funext x a
  simp [step,Graph.complementAt,irr v]

theorem flip_simple (sym : ∀ x y, R x y ↔ R y x) (irr : ∀ x, ¬ R x x) (v : B) :
    (∀ x y, Graph.complementAt R v x y ↔ Graph.complementAt R v y x) ∧
    (∀ x, ¬ Graph.complementAt R v x x) := by
  constructor
  · intro x y
    have := sym x y
    unfold Graph.complementAt
    grind
  · intro x
    simp [Graph.complementAt,irr]

variable [Finite B]

theorem Valid.step_forward (hv : v ∈ D) (sym : ∀ x y, R x y ↔ R y x)
    (irr : ∀ x, ¬ R x x) {a : B → Bits} (valid : Valid R D a) :
    Valid (Graph.complementAt R v) D (applyAt (step R v) a) := by
  intro x hx
  let u := fun y => (a y).1
  let w := fun y => (a y).2
  have first : (fun y => (applyAt (step R v) a y).1) =
      fun y => ¬ (u y ↔ (y = v ∧ w v)) := by
    funext y
    apply propext
    simp only [applyAt,step,u,w]
    grind
  rw [first,imageBit_local hx, imageBit_toggle hv, imageBit_toggle hv]
  change ¬ (w x ↔ R v x ∧ u x) ↔ _
  have orig : w x ↔ imageBit R D u x := valid x hx
  have piv : w v ↔ imageBit R D u v := valid v hv
  have rev := sym x v
  have no := irr v
  grind

theorem Valid.step_backward (hv : v ∈ D) (sym : ∀ x y, R x y ↔ R y x)
    (irr : ∀ x, ¬ R x x) {a : B → Bits} (valid : Valid (Graph.complementAt R v) D a) :
    Valid R D (applyAt (step R v) a) := by
  obtain ⟨sym',irr'⟩ := flip_simple sym irr v
  have h := step_forward hv sym' irr' valid
  rw [flip_involutive irr, same_step irr] at h
  exact h


/-- For every sequence of local complementations, the code of the final
    graph is exactly the image of the original code under a pointwise map. -/
theorem representation {G : Graph} {D : Set G.B} {R : G.B → G.B → Prop}
    (loc : G.LocallyEquivalent D R) :
    (∀ x y, R x y ↔ R y x) ∧ (∀ x, ¬ R x x) ∧
    ∃ t : G.B → Bits → Bits, ∀ b,
      Valid R D b ↔ ∃ a, Valid G.E D a ∧ b = applyAt t a := by
  induction loc with
  | start =>
    refine ⟨fun _ _ => ⟨G.symm,G.symm⟩, G.loopless, fun _ => id, ?_⟩
    intro b
    exact ⟨fun h => ⟨b,h,rfl⟩, fun ⟨a,h,eq⟩ => (show b = a from eq).symm ▸ h⟩
  | @step R prev v hv ih =>
    obtain ⟨sym,irr,t,ht⟩ := ih
    obtain ⟨sym',irr'⟩ := flip_simple sym irr v
    refine ⟨sym',irr', fun x => step R v x ∘ t x, ?_⟩
    intro b
    constructor
    · intro valid
      obtain ⟨a,ok,eq⟩ := (ht _).mp (valid.step_backward hv sym irr)
      refine ⟨a,ok,?_⟩
      change b = applyAt (step R v) (applyAt t a)
      rw [← eq,step_involutive irr]
    · rintro ⟨a,ok,rfl⟩
      exact ((ht (applyAt t a)).mpr ⟨a,ok,rfl⟩).step_forward hv sym irr

/-- Recover a single entry by taking the unit vector at y as the first
    coordinate of the transformed codeword and reading the second at x. -/
def Entry (R : B → B → Prop) (D : Set B) (t : B → Bits → Bits) (x y : B) : Prop :=
  ∃ a, Valid R D a ∧ (∀ z ∈ D, (t z (a z)).1 ↔ z = y) ∧ (t x (a x)).2

theorem entry_iff {G : Graph} {D : Set G.B} {R : G.B → G.B → Prop}
    (loc : G.LocallyEquivalent D R) :
    ∃ t, ∀ x ∈ D, ∀ y ∈ D, Entry G.E D t x y ↔ R x y := by
  obtain ⟨_,_,t,ht⟩ := representation loc
  refine ⟨t,?_⟩
  intro x hx y hy
  constructor
  · rintro ⟨a,ok,unit,bit⟩
    have code := (ht (applyAt t a)).mpr ⟨a,ok,rfl⟩
    have hits := (code x hx).mp bit
    have same : {z | z ∈ D ∧ R x z ∧ (applyAt t a z).1} =
        {z | z ∈ D ∧ R x z ∧ z = y} := by
      ext z
      simp only [Set.mem_ofPred_eq,applyAt]
      exact and_congr_right (fun hz => and_congr Iff.rfl (unit z hz))
    unfold imageBit at hits
    rw [same] at hits
    exact (imageBit_single hy R x).mp hits
  · intro edge
    let b := fun z => (z = y, imageBit R D (fun w => w = y) z)
    have code : Valid R D b := fun _ _ => Iff.rfl
    obtain ⟨a,ok,eq⟩ := (ht b).mp code
    refine ⟨a,ok,?_⟩
    change (∀ z ∈ D, (applyAt t a z).1 ↔ z = y) ∧ (applyAt t a x).2
    rw [← eq]
    exact ⟨fun _ _ => Iff.rfl,(imageBit_single hy R x).mpr edge⟩

end Seese.VertexCode
