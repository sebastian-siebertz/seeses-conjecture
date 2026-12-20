module

public import Seese.GridSteps

/-! The grid coordinates used to verify the two shifts are external to
the formulas. The last column needs one further mark to remove the step
that would cross the end of a row. -/

@[expose] public section

namespace Seese.Grid

variable {B L : Type} {t : ℕ} {G : Graph}

def Distinct (p : Fin t → Fin t → B) : Prop :=
  ∀ i j k l, p i j = p k l → i = k ∧ j = l

def transpose (p : Fin t → Fin t → B) (i j : Fin t) := p j i

theorem Distinct.transpose {p : Fin t → Fin t → B} (h : Distinct p) :
    Distinct (Grid.transpose p) := fun _ _ _ _ e => (h _ _ _ _ e).symm

def pos (i j : Fin t) : Fin (t*t) :=
  ⟨t*i.val+j.val,by
    have le := Nat.mul_le_mul_left t i.isLt
    rw [Nat.mul_succ] at le
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (t*i.val)) le⟩

private theorem unique_pos {a b c d : ℕ} (hb : b < t) (hd : d < t) :
    t*a+b = t*c+d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    have h := congrArg (· % t) eq
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at h
    rw [h] at eq
    exact ⟨Nat.mul_left_cancel (Nat.zero_lt_of_lt hb) (Nat.add_right_cancel eq),h⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem pos_distinct : Distinct (t := t) pos := by
  intro i j k l eq
  have h := (unique_pos j.isLt l.isLt).mp (Fin.ext_iff.mp eq)
  exact ⟨Fin.ext h.1,Fin.ext h.2⟩

theorem horizontal (i j k l : Fin t) :
    j.val + 1 < t ∧ (pos i j).val + 1 = (pos k l).val ↔
      i = k ∧ j.val + 1 = l.val := by
  change _ ∧ t*i.val+j.val+1 = t*k.val+l.val ↔ _
  rw [Nat.add_assoc]
  constructor
  · rintro ⟨bound,e⟩
    have h := (unique_pos bound l.isLt).mp e
    exact ⟨Fin.ext h.1,h.2⟩
  rintro ⟨rfl,e⟩
  rw [e]
  exact ⟨l.isLt,rfl⟩

theorem vertical (i j k l : Fin t) :
    (pos i j).val + t = (pos k l).val ↔ j = l ∧ i.val + 1 = k.val := by
  change t*i.val+j.val+t = t*k.val+l.val ↔ _
  rw [Nat.add_right_comm,← Nat.mul_succ,unique_pos j.isLt l.isLt,and_comm,Fin.ext_iff]

/-- A fixed formula with marks and a unary guard for the starting vertex
defines the forward steps in the lines of the array. -/
def Steps (ψ : GraphFormula L) (G : Graph) (p : Fin t → Fin t → G.B) : Prop :=
  ∃ (w : L → Set G.B) (A : Set G.B), ∀ i j k l,
    (p i j ∈ A ∧ GraphFormula.eval ψ G w (p i j) (p k l)) ↔ i = k ∧ j.val + 1 = l.val

theorem both_steps {ψ : GraphFormula L} (ht : 0 < t)
    {f : Fin (t*t) → G.B} (hf : Function.Injective f)
    (h : ∀ a : ℕ, a ≤ t → ∃ w : L → Set G.B, ∀ i j,
      GraphFormula.eval ψ G w (f i) (f j) ↔ i.val + a = j.val) :
    ∃ p : Fin t → Fin t → G.B, Distinct p ∧ Steps ψ G p ∧ Steps ψ G (transpose p) := by
  let p := fun i j : Fin t => f (pos i j)
  have hp : Distinct p := fun _ _ _ _ eq => pos_distinct _ _ _ _ (hf eq)
  obtain ⟨w,hw⟩ := h 1 ht
  obtain ⟨v,hv⟩ := h t le_rfl
  let A : Set G.B := {x | ∃ i j : Fin t, p i j = x ∧ j.val + 1 < t}
  have guard (i j : Fin t) : p i j ∈ A ↔ j.val + 1 < t := by
    refine ⟨?_,fun bound => ⟨i,j,rfl,bound⟩⟩
    rintro ⟨k,l,eq,bound⟩
    rw [← (hp _ _ _ _ eq).2]
    exact bound
  refine ⟨p,hp,⟨w,A,?_⟩,⟨v,Set.univ,?_⟩⟩
  · intro i j k l
    exact (and_congr (guard i j) (hw _ _)).trans (horizontal i j k l)
  intro i j k l
  exact (and_iff_right (Set.mem_univ _)).trans ((hv _ _).trans (vertical j i l k))

end Seese.Grid
