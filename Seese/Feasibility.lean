module

public import Seese.MinimaDefs

/-! Section 7.1. The test for existence of a feasible order. -/

@[expose] public section

namespace Seese

variable {B : Type*} {P : B → Set B → Prop}

def CanContinue (P : B → Set B → Prop) : Prop :=
  ∀ S : Set B, (∃ x, x ∉ S) → ∃ x, x ∉ S ∧ P x S

/-- Even if S is not a prefix, the first point outside S can be taken. -/
theorem Feasible.canContinue {r : B → ℕ} (h : Feasible P r) (inc : Increasing P) :
    CanContinue P := by
  intro S hS
  obtain ⟨x, hx⟩ := hS
  induction x using (measure r).wf.induction with
  | h x ih =>
    by_cases earlier : ∃ y, r y < r x ∧ y ∉ S
    · obtain ⟨y, hy, hys⟩ := earlier
      exact ih y hy hys
    refine ⟨x, hx, inc ?_ hx (h.2 x)⟩
    intro y hy
    by_contra hys
    exact earlier ⟨y, hy, hys⟩

/-- Complete a partial run. The list only bounds the number of unread points. -/
private theorem extend_run (cont : CanContinue P) (l : List B)
    (S : Set B) (cover : ∀ x, x ∉ S → x ∈ l) :
    ∃ r : B → ℕ, (∀ x ∉ S, ∀ y ∉ S, r x = r y → x = y) ∧
      ∀ x ∉ S, P x {y | y ∈ S ∨ r y < r x} := by
  classical
  induction l using (measure List.length).wf.induction generalizing S with
  | h l ih =>
    by_cases h : ∃ x, x ∉ S
    · obtain ⟨b, hb, step⟩ := cont S h
      have bl := cover b hb
      have short : (l.erase b).length < l.length := by
        rw [List.length_erase_of_mem bl]
        have := List.length_pos_of_mem bl
        omega
      obtain ⟨r, hinj, hr⟩ := ih (l.erase b) short (insert b S) (by
        intro x hx
        have hne : x ≠ b := fun he => hx (Or.inl he)
        exact (List.mem_erase_of_ne hne).mpr (cover x (fun he => hx (Or.inr he))))
      refine ⟨fun x => if x = b then 0 else r x + 1, ?_, ?_⟩
      · intro x hx y hy he
        by_cases xb : x = b <;> by_cases yb : y = b
        · exact xb.trans yb.symm
        · simp [xb, yb] at he
        · simp [xb, yb] at he
        simp only [xb, yb, ↓reduceIte, Nat.succ.injEq] at he
        exact hinj x (fun h => h.elim xb hx) y (fun h => h.elim yb hy) he
      · intro x hx
        by_cases xb : x = b
        · subst x
          simpa using step
        have hxs : x ∉ insert b S := fun h => h.elim xb hx
        refine Eq.mpr (congrArg (P x) ?_) (hr x hxs)
        apply Set.ext
        intro y
        have ins : y ∈ insert b S ↔ y = b ∨ y ∈ S := Iff.rfl
        simp only [Set.mem_ofPred_eq, ins]
        by_cases yb : y = b
        · simp [yb, xb]
        simp [yb, xb]
    · exact ⟨fun _ => 0, fun x hx => (h ⟨x, hx⟩).elim, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem CanContinue.feasible [Finite B] (cont : CanContinue P) : ∃ r, Feasible P r := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  obtain ⟨r, hi, hr⟩ := extend_run cont (List.ofFn e.symm) ∅
    (fun x _ => List.mem_ofFn.mpr ⟨e x, e.symm_apply_apply x⟩)
  exact ⟨r, fun {x y} h => hi x (by simp) y (by simp) h, fun x => by
    simpa using hr x (by simp)⟩

theorem feasibility_iff [Finite B] (inc : Increasing P) :
    (∃ r, Feasible P r) ↔ CanContinue P :=
  ⟨fun ⟨_, h⟩ => h.canContinue inc, CanContinue.feasible⟩

end Seese
