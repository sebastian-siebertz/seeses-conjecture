module

public import Seese.RankMinor
public import Mathlib.Data.Set.Card

/-! A direct proof of the parity-MSO representation of vertex-minors.
    First we compute how local complementation acts on binary vectors. -/

@[expose] public section

namespace Seese.VertexCode

variable {B : Type} [Finite B] {D : Set B} {R : B → B → Prop} {v x : B}

def odd (S : Set B) : Prop := ¬ (S.ncard % 2 = 0)

/-- Symmetric difference adds parities. -/
theorem odd_add (S T : Set B) :
    odd {x | ¬ (x ∈ S ↔ x ∈ T)} ↔ ¬ (odd S ↔ odd T) := by
  have st : Disjoint (S \ T) (T \ S) := Set.disjoint_sdiff_right.mono_left Set.sdiff_subset
  have eq (U W : Set B) : (U \ W).ncard + (U ∩ W).ncard = U.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_sdiff_left.mono_right Set.inter_subset_right),
      Set.sdiff_union_inter]
  have e1 := eq S T
  have e2 := eq T S
  rw [Set.inter_comm] at e2
  unfold odd
  rw [show {x | ¬ (x ∈ S ↔ x ∈ T)} = (S \ T) ∪ (T \ S) by grind,
    Set.ncard_union_eq st]
  omega

omit [Finite B] in
theorem odd_single (x : B) (p : Prop) :
    odd {z | z = x ∧ p} ↔ p := by
  by_cases hp : p
  · rw [show {z | z = x ∧ p} = ({x} : Set B) by grind]
    simp [odd,hp]
  simp [odd,hp]

/-- Matrix-vector product over the two-element field. -/
def imageBit (R : B → B → Prop) (D : Set B) (u : B → Prop) (x : B) : Prop :=
  odd {y | y ∈ D ∧ R x y ∧ u y}

omit [Finite B] in
theorem imageBit_single (hv : v ∈ D) (R : B → B → Prop) (x : B) :
    imageBit R D (fun y => y = v) x ↔ R x v := by
  unfold imageBit
  rw [show {y | y ∈ D ∧ R x y ∧ y = v} = {y | y = v ∧ R x v} by grind]
  exact odd_single _ _

theorem imageBit_toggle (hv : v ∈ D) (R : B → B → Prop) (u : B → Prop) (x : B) (p : Prop) :
    imageBit R D (fun y => ¬ (u y ↔ (y = v ∧ p))) x ↔
      ¬ (imageBit R D u x ↔ (R x v ∧ p)) := by
  unfold imageBit
  rw [← odd_single v (R x v ∧ p),← odd_add]
  apply Iff.of_eq
  apply congrArg odd
  ext z
  simp only [Set.mem_ofPred_eq]
  grind

/-- A neighbor of v gains the row of v, except at its own diagonal entry. -/
theorem imageBit_local (hx : x ∈ D) (R : B → B → Prop) (v : B) (u : B → Prop) :
    imageBit (Graph.complementAt R v) D u x ↔
      ¬ (imageBit R D u x ↔ (R v x ∧ ¬ (imageBit R D u v ↔ u x))) := by
  by_cases yes : R v x
  · simp only [yes,true_and]
    unfold imageBit
    rw [← odd_single x (u x),← odd_add,← odd_add]
    apply Iff.of_eq
    apply congrArg odd
    ext z
    simp only [Set.mem_ofPred_eq,Graph.complementAt]
    grind
  have eq : Graph.complementAt R v x = R x := by
    funext y
    simp [Graph.complementAt,yes]
  simp [imageBit,eq,yes]

end Seese.VertexCode
