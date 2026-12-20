module

public import Seese.Register
public import Seese.ActivationRule
public import Mathlib.Data.Fintype.Option

/-! Section 7.3. Successive questions answered in one activation order. -/

@[expose] public section

namespace Seese.Term

/-- Every input to a question is available in the register list. -/
def Closed (l : List Term) : Prop :=
  ∀ {n : ℕ} {e : Bool} {φ : FO 0 (n+2)} {u : Fin n → Term},
    ask e φ u ∈ l → ∀ i, u i ∈ l

/-- A bank of registers described by a fixed finite collection of unary
    parameters, a rule and one formula for each question already answered.
    Every order satisfying the rule must witness every answer. -/
structure Bank where
  L : Type
  finite : Finite L
  p : RuleFormula L
  stored : List Term
  closed : Closed stored
  R : Term → SetFormula L
  correct : ∀ M : RowMatrix, (∃ r, M.ActivationOrder r) →
    ∃ s : L → Set M.B, Increasing (p.eval M s) ∧ (∃ r, Feasible (p.eval M s) r) ∧
      ∀ r, Feasible (p.eval M s) r → M.ActivationOrder r ∧
        ∀ q ∈ stored, ∀ a x, x ∈ (R q).eval M s a ↔ q.get M r a = some x

namespace Bank

def start : Bank where
  L := Empty
  finite := inferInstance
  p := RuleFormula.activation
  stored := []
  closed := by intro n e φ u h; cases h
  R := fun _ => MSO.yes
  correct := by
    intro M h
    refine ⟨Empty.elim, ?_⟩
    rw [RuleFormula.activation_eval]
    exact ⟨M.rule_increasing, h, fun _ hr => ⟨hr, fun _ h => (List.not_mem_nil h).elim⟩⟩

theorem add (b : Bank) {n : ℕ} (e : Bool) (φ : FO 0 (n+2)) (u : Fin n → Term)
    (hu : ∀ i, u i ∈ b.stored) :
    ∃ c : Bank, c.stored = ask e φ u :: b.stored := by
  classical
  let : Finite b.L := b.finite
  let R := b.R ∘ u
  let T (q : Term) := if q = ask e φ u then register b.p e φ R
    else RuleFormula.liftSets (b.R q)
  refine ⟨⟨Option (Option b.L), inferInstance,
    b.p.marked (withTarget e (candidates e φ R)), ask e φ u :: b.stored, ?_, T, ?_⟩, rfl⟩
  · intro m e' ψ w hw j
    rcases List.mem_cons.mp hw with he | h
    · cases he
      exact List.mem_cons_of_mem _ (hu j)
    · exact List.mem_cons_of_mem _ (b.closed h j)
  · intro M h
    obtain ⟨s,hi,hf,hR⟩ := b.correct M h
    obtain ⟨D,N,hi',hf',ha⟩ := register_step b.p e φ R u M s hi hf
      (fun r hr a i => (hR r hr).2 _ (hu i) a)
    refine ⟨bindOne D (bindOne N s), hi',hf',?_⟩
    intro r hr
    obtain ⟨old,ans⟩ := ha r hr
    refine ⟨(hR r old).1, ?_⟩
    intro q hq a x
    unfold T
    split
    next eq =>
      subst q
      exact ans a x
    next ne =>
      exact (hR r old).2 q ((List.mem_cons.mp hq).resolve_left ne) a x


theorem extend_list {I : Type} (b : Bank) (u : I → Term)
    (step : ∀ i, ∀ b : Bank, ∃ c : Bank, u i ∈ c.stored ∧ b.stored ⊆ c.stored)
    (l : List I) :
    ∃ c : Bank, (∀ i ∈ l, u i ∈ c.stored) ∧ b.stored ⊆ c.stored := by
  induction l with
  | nil => exact ⟨b, by simp, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨c, hc, hb⟩ := ih
    obtain ⟨d, hi, hcd⟩ := step i c
    refine ⟨d, ?_, fun _ h => hcd (hb h)⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hcd (hc j hj)

theorem extend (q : Term) (b : Bank) :
    ∃ c : Bank, q ∈ c.stored ∧ b.stored ⊆ c.stored := by
  induction q generalizing b with
  | @ask n e φ u ih =>
    obtain ⟨c,hc,hb⟩ := extend_list b u ih (List.finRange n)
    obtain ⟨d,hd⟩ := c.add e φ u (fun i => hc i (List.mem_finRange i))
    refine ⟨d, ?_⟩
    rw [hd]
    exact ⟨List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ (hb h)⟩

/-- All the answers in any prescribed finite list are simultaneously
    MSO-definable, uniformly over all matrices admitting activation orders. -/
theorem compile (l : List Term) : ∃ b : Bank, l ⊆ b.stored := by
  obtain ⟨b,hb,_⟩ := extend_list start id extend l
  exact ⟨b, fun _ h => hb _ h⟩

end Bank
end Seese.Term
