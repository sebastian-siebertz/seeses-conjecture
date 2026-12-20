module

public import Seese.Choice
public import Seese.Quantifiers
public import Seese.Terms

/-! Section 7.3. Compile a question to MSO after its parameter registers have
    already been computed. An empty parameter makes the answer empty. -/

@[expose] public section

namespace Seese

namespace Term

variable {L B : Type} {n : ℕ}

def candidates (early : Bool) (φ : FO 0 (n+2)) (R : Fin n → SetFormula L) :
    SetFormula L :=
  .exFin n (.conj
    (.andFin fun j => (R j).rename (fun b => if b then .inl j else .inr false) id)
    (.fo φ (prepend (.inr true) (prepend (.inr (!early)) Sum.inl)) Fin.elim0))

theorem candidates_eval (early : Bool) (φ : FO 0 (n+2)) (R : Fin n → SetFormula L)
    (M : RowMatrix) (s : L → Set M.B) (a : M.B) (w : Fin n → Option M.B)
    (ok : ∀ i y, y ∈ (R i).eval M s a ↔ w i = some y) :
    (candidates early φ R).eval M s a = eligible early φ M a w := by
  apply Set.ext
  intro y
  let v : Bool → M.B := fun b => if b then y else a
  change (candidates early φ R).holds M v s ↔ _
  rw [candidates, MSO.exFin_iff]
  apply exists_congr
  intro u
  rw [MSO.holds, MSO.andFin_iff]
  apply and_congr
  · apply forall_congr'
    intro j
    rw [MSO.holds]
    have eq : Sum.elim u v ∘ (fun b : Bool => if b then Sum.inl j else Sum.inr false) =
        (fun b : Bool => if b then u j else a) := by
      funext b
      cases b <;> rfl
    rw [eq]
    exact ok j (u j)
  · rw [MSO.holds]
    have e : Sum.elim u v ∘ prepend (.inr true) (prepend (.inr (!early)) Sum.inl) =
        prepend y (prepend (if early then a else y) u) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => cases early <;> rfl
        | succ j => simp [prepend]
    have h : s ∘ (Fin.elim0 : Fin 0 → L) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [e, h]

/-- Add the target itself for an earlier-row question. -/
def withTarget (early : Bool) (f : SetFormula L) : SetFormula L :=
  if early then .neg (.conj (.neg (.eq true false)) (.neg f)) else f

def readAnswer (early : Bool) (f : SetFormula L) : SetFormula L :=
  if early then .conj f (.neg (.eq true false)) else f

theorem sentinel {r : B → ℕ} (A : Set B) (a x : B) :
    Starts r (insert a A) x ∧ x ≠ a ↔ Starts r {y | y ∈ A ∧ r y < r a} x := by
  constructor
  · rintro ⟨hx,hne⟩
    exact ⟨⟨hx.1.resolve_left hne, hx.2 a (.inl rfl) hne.symm⟩,
      fun y hy => hx.2 y (.inr hy.1)⟩
  · intro hx
    refine ⟨⟨.inr hx.1.1, ?_⟩, fun h => (Nat.ne_of_lt hx.1.2) (congrArg r h)⟩
    intro y hy hne
    rcases hy with eq | hy
    · subst y
      exact hx.1.2
    rcases Nat.lt_or_ge (r y) (r a) with h | h
    · exact hx.2 y ⟨hy,h⟩ hne
    · exact Nat.lt_of_lt_of_le hx.1.2 h


theorem decode (early : Bool) (f : SetFormula L) {L' : Type} (out : SetFormula L')
    (M : RowMatrix) (s : L → Set M.B) (s' : L' → Set M.B) (r : M.B → ℕ)
    (ok : ∀ a x, x ∈ out.eval M s' a ↔ Starts r ((withTarget early f).eval M s a) x)
    (a x : M.B) :
    x ∈ (readAnswer early out).eval M s' a ↔
      Starts r {y | y ∈ f.eval M s a ∧ (early = true → r y < r a)} x := by
  cases early with
  | false =>
    simpa [readAnswer,withTarget] using ok a x
  | true =>
    have e : (withTarget true f).eval M s a = insert a (f.eval M s a) := by
      apply Set.ext
      intro y
      change _ ↔ y = a ∨ y ∈ f.eval M s a
      simp [withTarget, SetFormula.eval, MSO.holds, or_iff_not_imp_left]
    have eq := ok a x
    rw [e] at eq
    change x ∈ out.eval M s' a ∧ x ≠ a ↔ _
    rw [eq, sentinel]
    simp

/-- Strengthen the current rule by two marks and compute the answer relation. -/
def register (p : RuleFormula L) (early : Bool) (φ : FO 0 (n+2)) (R : Fin n → SetFormula L) :
    SetFormula (Option (Option L)) :=
  readAnswer early (p.answer (withTarget early (candidates early φ R)))

theorem register_step (p : RuleFormula L) (early : Bool) (φ : FO 0 (n+2))
    (R : Fin n → SetFormula L) (args : Fin n → Term)
    (M : RowMatrix) (s : L → Set M.B) (inc : Increasing (p.eval M s))
    (feas : ∃ r, Feasible (p.eval M s) r)
    (good : ∀ r, Feasible (p.eval M s) r →
      ∀ a i x, x ∈ (R i).eval M s a ↔ (args i).get M r a = some x) :
    ∃ D N : Set M.B,
      let s' := bindOne D (bindOne N s)
      let P' := (p.marked (withTarget early (candidates early φ R))).eval M s'
      Increasing P' ∧ (∃ r, Feasible P' r) ∧
        ∀ r, Feasible P' r → Feasible (p.eval M s) r ∧
          ∀ a x, x ∈ (register p early φ R).eval M s' a ↔
            (ask early φ args).get M r a = some x := by
  obtain ⟨D,N,hi,hf,ha⟩ := p.choose (withTarget early (candidates early φ R)) M s inc feas
  refine ⟨D,N,hi,hf,?_⟩
  intro r hr
  obtain ⟨h,hh⟩ := ha r hr
  refine ⟨h,?_⟩
  intro a x
  rw [register, decode early (candidates early φ R) _ M s _ r hh,
    candidates_eval _ _ _ _ _ _ _ (good r h a), get, first_iff]

end Term
end Seese
