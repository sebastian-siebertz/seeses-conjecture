module

public import Seese.Useful

/-! Section 8.2. Extracting a useful example from a round of restrictions. -/
@[expose] public section

namespace Seese.Collision

variable {I U B : Type} {Y : I → Type} {n p : ℕ}

/-- The current pool shrinks. One of this round's examples rules out a
member of the fixed hidden set which still belonged to the pool. The search
does not have to identify this example. -/
def Progress (D : B → Prop) (T : ∀ i, Y i → B → Prop)
    (allowed : (Σ i, Y i) → Prop) (P Q : Set B) : Prop :=
  Q ⊆ P ∧ ∃ e, allowed e ∧ (∀ z ∈ Q, ¬ Rejects T e z) ∧
    ∃ z ∈ P, D z ∧ Rejects T e z

/-- State is the invariant of a pool, and allowed describes the examples
available in a given round. We use this argument twice, first for columns
and then for rows. -/
theorem extract_examples {D : B → Prop} {T : ∀ i, Y i → B → Prop}
    {state : ℕ → Set B → Prop} {allowed : ℕ → (Σ i, Y i) → Prop}
    {P : Set B} (init : state 0 P)
    (step : ∀ i < n, ∀ S, state i S →
      ∃ Q, state (i+1) Q ∧ Progress D T (allowed i) S Q) :
    ∃ (e : Fin n → Σ i, Y i), (∀ j, allowed j.val (e j)) ∧ ∀ j,
      ∃ z ∈ P, D z ∧ Rejects T (e j) z ∧ ∀ j' < j, ¬ Rejects T (e j') z := by
  induction n generalizing P state allowed with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨Q, hQ, sub, ex, can, pass, z, hz, dz, rej⟩ := step 0 (Nat.zero_lt_succ n) P init
    obtain ⟨es, admissible, fresh⟩ :=
      ih (state := fun i => state (i+1)) (allowed := fun i => allowed (i+1))
        hQ (fun i hi => step (i+1) (Nat.succ_lt_succ hi))
    refine ⟨Fin.cases (motive := fun _ => Σ i, Y i) ex es, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact can
      | succ j => exact admissible j
    intro j
    cases j using Fin.cases with
    | zero =>
      exact ⟨z, hz, dz, rej, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ j =>
      obtain ⟨w, hw, dw, out, before⟩ := fresh j
      refine ⟨w, sub hw, dw, out, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact fun _ => pass w hw
      | succ i => exact fun hi => before i (Fin.succ_lt_succ_iff.mp hi)

/-- The finite trials are run for every admissible choice of examples.
The preceding lemma supplies one successful choice. -/
theorem progress_hit {R : U → B → Prop} {T : ∀ i, Y i → B → Prop}
    {state : ℕ → Set B → Prop} {allowed : ℕ → (Σ i, Y i) → Prop}
    {P known : Set B} {u : U}
    (palette : List I) (hall : ∀ i, i ∈ palette)
    (pos : 0 < n) (large : palette.length * p ≤ n)
    (init : state 0 P)
    (step : ∀ i < n, ∀ S, state i S →
      ∃ Q, state (i+1) Q ∧ Progress (R u) T (allowed i) S Q)
    (trials : ∀ (e : Fin n → Σ i, Y i), (∀ j, allowed j.val (e j)) →
      KnowsTrials R T e p known) :
    ∃ z ∈ known, R u z := by
  obtain ⟨e, he, hu⟩ := extract_examples init step
  have useful : ∀ j, Useful R T e u j := by
    intro j
    obtain ⟨z, _, hR, hT, prev⟩ := hu j
    exact ⟨z, hR, hT, prev⟩
  obtain ⟨z, hz, hR, _⟩ := useful_hit palette hall pos large (trials e he) useful
  exact ⟨z, hz, hR⟩

end Seese.Collision
