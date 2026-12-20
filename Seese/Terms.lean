module

public import Seese.Activation
public import Seese.Heights

/-! A finite collection of question terms represents the registers of a bounded
    search. We may ask every question that could be needed on any branch. -/

@[expose] public section

namespace Seese

/-- Slot zero is the proposed answer. For an earlier-row question, slot one is
    the target. For an unrestricted question it repeats the proposed answer.
    All subsequent slots refer to the answers to smaller questions. -/
inductive Term where
  | ask {n : ℕ} (early : Bool) (φ : FO 0 (n+2)) (args : Fin n → Term)

namespace Term

variable {B : Type} {n : ℕ}

noncomputable def first (r : B → ℕ) (A : Set B) : Option B := by
  classical
  exact if h : ∃ y, Starts r A y then some h.choose else none

theorem first_iff {r : B → ℕ} {A : Set B} {y : B} :
    first r A = some y ↔ Starts r A y := by
  unfold first
  split
  next h => exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
    fun hy => congrArg some (h.choose_spec.unique hy)⟩
  next h => exact ⟨fun e => by contradiction, fun hy => (h ⟨y,hy⟩).elim⟩

def eligible (early : Bool) (φ : FO 0 (n+2)) (M : RowMatrix)
    (a : M.B) (w : Fin n → Option M.B) : Set M.B :=
  {y | ∃ u : Fin n → M.B, (∀ i, w i = some (u i)) ∧
    FO.holds M Fin.elim0 φ (prepend y (prepend (if early then a else y) u))}

/-- For proofs we evaluate terms in one order. The compiler constructs their
    values by MSO without using this order as input. -/
noncomputable def get (q : Term) (M : RowMatrix) (r : M.B → ℕ) (a : M.B) : Option M.B :=
  match q with
  | .ask early φ args =>
    first r {y | y ∈ eligible early φ M a (fun i => (args i).get M r a) ∧
      (early = true → r y < r a)}

theorem first_none {r : B → ℕ} (hr : Function.Injective r) {A : Set B} :
    first r A = none ↔ ¬ A.Nonempty := by
  constructor
  · intro hn h
    obtain ⟨x, hx⟩ := exists_starts hr h
    have := first_iff.mpr hx
    rw [hn] at this
    contradiction
  · intro he
    cases e : first r A with
    | none => rfl
    | some x => exact (he ⟨x, (first_iff.mp e).1⟩).elim

variable {M : RowMatrix} {r : M.B → ℕ} {a : M.B}
  {args : Fin n → Term} {u : Fin n → M.B} {early : Bool} {φ : FO 0 (n+2)}

theorem eligible_eq (hu : ∀ i, (args i).get M r a = some (u i)) :
    eligible early φ M a (fun i => (args i).get M r a) =
      {y | φ.test M (prepend (if early then a else y) u) y} := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨v,hv,h⟩
    have eq : v = u := funext (fun i => Option.some.inj ((hv i).symm.trans (hu i)))
    subst v
    exact h
  · exact fun h => ⟨u,hu,h⟩

theorem get_some_iff {x : M.B} (hu : ∀ i, (args i).get M r a = some (u i)) :
    (ask early φ args).get M r a = some x ↔
      Starts r {y | φ.test M (prepend (if early then a else y) u) y ∧
        (early = true → r y < r a)} x := by
  rw [get, eligible_eq hu, first_iff]
  rfl

theorem get_none_iff (hr : Function.Injective r)
    (hu : ∀ i, (args i).get M r a = some (u i)) :
    (ask early φ args).get M r a = none ↔
      ¬ ∃ y, φ.test M (prepend (if early then a else y) u) y ∧
        (early = true → r y < r a) := by
  rw [get, eligible_eq hu, first_none hr]
  rfl

def known (l : List Term) (M : RowMatrix) (r : M.B → ℕ) (a : M.B) : Set M.B :=
  {x | ∃ q ∈ l, q.get M r a = some x}

def Same (l : List Term) (M : RowMatrix) (r : M.B → ℕ) (a b : M.B) : Prop :=
  ∀ q ∈ l, q.get M r a = q.get M r b ∧ ∀ x, q.get M r a = some x →
    (M.E x a ↔ M.E x b) ∧ (x = a ↔ x = b)

def Separates (l : List Term) (𝓜 : Set RowMatrix) : Prop :=
  ∀ M ∈ 𝓜, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ b ∈ M.V, Same l M r a b → a = b

theorem same_sub {M : RowMatrix} {r : M.B → ℕ} {a b : M.B} {l l' : List Term}
    (h : Same l M r a b) (sub : ∀ q ∈ l', q ∈ l) : Same l' M r a b :=
  fun q hq => h q (sub q hq)

theorem known_mono {l l' : List Term} (sub : ∀ q ∈ l, q ∈ l') (M : RowMatrix)
    (r : M.B → ℕ) (a : M.B) : known l M r a ⊆ known l' M r a := by
  rintro x ⟨q, hq, hx⟩
  exact ⟨q, sub q hq, hx⟩

end Term
end Seese
