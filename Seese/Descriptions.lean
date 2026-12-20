module

public import Seese.Bank
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-! Extract a color and a tuple of earlier rows from the registers. -/

@[expose] public section

namespace Seese.Term

variable {M : RowMatrix} {r : M.B → ℕ} {a b : M.B} {l : List Term}

def early : Term → Bool
  | ask e _ _ => e

/-- Only the answers to questions of the second kind can go into the tuple. -/
noncomputable def kept (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (q : Term) :
    Option M.B :=
  if q.early then q.get M r a else none

theorem kept_spec {q : Term} {y : M.B} (hy : kept M r a q = some y) :
    q.get M r a = some y ∧ r y < r a := by
  cases q with
  | ask e φ u =>
    cases e with
    | false => simp [kept,early] at hy
    | true =>
      simp only [kept,early, ↓reduceIte] at hy
      refine ⟨hy, ?_⟩
      rw [get, first_iff] at hy
      exact hy.1.2 rfl

abbrev Color (n : ℕ) := Fin n → Prop × Prop × Prop

/-- Three bits per register. Was it empty? Did we see a one? Did we see
    the target itself? The type Prop has two elements by propositional extensionality. -/
noncomputable def flags (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (q : Term) :
    Prop × Prop × Prop :=
  (q.get M r a = none, ∃ y, q.get M r a = some y ∧ M.E y a, q.get M r a = some a)

noncomputable def record (l : List Term) (M : RowMatrix) (r : M.B → ℕ) (a : M.B) :
    Color l.length × List M.B :=
  (flags M r a ∘ l.get, l.filterMap (kept M r a))

theorem record_before {x : M.B} (h : x ∈ (record l M r a).2) : r x < r a := by
  obtain ⟨q,_,hq⟩ := List.mem_filterMap.mp h
  exact (kept_spec hq).2

private theorem unpack {A B : Type} {f g : A → Option B} {w : List A}
    (empty : ∀ q ∈ w, f q = none ↔ g q = none)
    (same : w.filterMap f = w.filterMap g) : ∀ q ∈ w, f q = g q := by
  induction w with
  | nil => simp
  | cons q w ih =>
    have e := empty q List.mem_cons_self
    have next := ih (fun x hx => empty x (List.mem_cons_of_mem q hx))
    cases h : f q <;> cases k : g q <;> simp [h,k] at e same
    · exact fun _ hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ h.trans k.symm) (next same _)
    · exact fun _ hx => (List.mem_cons.mp hx).elim
        (fun eq => eq ▸ h.trans ((congrArg some same.1).trans k.symm)) (next same.2 _)


/-- Reconstruct the unrestricted answers by recursion on the question.
    Once its parameters agree, the same order gives the same first answer. -/
theorem record_same (hc : Closed l) (he : record l M r a = record l M r b) :
    Same l M r a b := by
  have hf (q : Term) (hq : q ∈ l) : flags M r a q = flags M r b q := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
    exact congrFun (congrArg Prod.fst he) i
  have hk : ∀ q ∈ l, kept M r a q = kept M r b q := by
    apply unpack _ (congrArg Prod.snd he)
    intro q hq
    have e := congrArg Prod.fst (hf q hq)
    change (q.get M r a = none) = (q.get M r b = none) at e
    unfold kept
    split
    · exact Iff.of_eq e
    · rfl
  have all_answers (q : Term) (hq : q ∈ l) : q.get M r a = q.get M r b := by
    induction q with
    | ask e φ u ih =>
      cases e with
      | true => simpa only [kept,early, ↓reduceIte] using hk _ hq
      | false =>
        have same : (fun i => (u i).get M r a) = (fun i => (u i).get M r b) :=
          funext fun i => ih i (hc hq i)
        rw [get, get, same]
        simp [eligible]
  intro q hq
  have eq := all_answers q hq
  refine ⟨eq, ?_⟩
  intro x hx
  have h := hf q hq
  simpa [flags, hx, eq.symm] using h

/-- Give each possible color its own mark. For each output position and
    register, a further unary mark indicates when to read that register. -/
abbrev Marks (b : Bank) :=
  b.L ⊕ Color b.stored.length ⊕ (Fin b.stored.length × Fin b.stored.length)

def Bank.scheme (b : Bank) : Scheme (Marks b) (Color b.stored.length) b.stored.length where
  color := fun c => .mem () (.inr (.inl c))
  entry := fun j => .orFin fun i =>
    .conj (.mem false (.inr (.inr (j,i)))) ((b.R (b.stored.get i)).rename id Sum.inl)

noncomputable def Bank.marks (b : Bank) (M : RowMatrix) (s : b.L → Set M.B)
    (r : M.B → ℕ) : Marks b → Set M.B
  | .inl v => s v
  | .inr (.inl c) => {a | (record b.stored M r a).1 = c}
  | .inr (.inr (j,i)) => {a | ∃ y, (record b.stored M r a).2[j.val]? = some y ∧
      (b.stored.get i).get M r a = some y}


theorem Bank.realizes (b : Bank) (s : b.L → Set M.B)
    (h : ∀ q ∈ b.stored, ∀ a x, x ∈ (b.R q).eval M s a ↔ q.get M r a = some x) :
    b.scheme.Realizes M (b.marks M s r) (fun v => record b.stored M r v.val) := by
  intro v
  refine ⟨List.length_filterMap_le _ _, fun _ => Iff.rfl, ?_⟩
  intro j y
  unfold Bank.scheme
  rw [MSO.orFin_iff]
  have hr (i : Fin b.stored.length) :
      ((b.R (b.stored.get i)).rename id (Sum.inl : b.L → Marks b)).holds M
        (fun z => if z then y else v.val) (b.marks M s r) ↔
      (b.stored.get i).get M r v.val = some y := by
    exact h _ (List.get_mem _ _) _ _
  constructor
  · rintro ⟨i,hi⟩
    rw [MSO.holds, hr] at hi
    obtain ⟨⟨x, hx, hq⟩, hy⟩ := hi
    exact Option.some.inj (hq.symm.trans hy) ▸ hx
  · intro hy
    obtain ⟨q,hq,keep⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hy)
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hq
    have hg := (kept_spec keep).1
    refine ⟨i, ?_⟩
    rw [MSO.holds, hr]
    exact ⟨⟨y,hy,hg⟩,hg⟩

/-- The uniform MSO conclusion of Theorem 13 follows from a finite list
    separating the targets in every activation order. -/
theorem Separates.uniform {𝓜 : Set RowMatrix} (sep : Separates l 𝓜)
    (orders : ∀ M ∈ 𝓜, ∃ r, M.ActivationOrder r) : UniformDescriptions 𝓜 := by
  obtain ⟨b,sub⟩ := Bank.compile l
  let : Finite b.L := b.finite
  refine ⟨Marks b, Color b.stored.length, inferInstance, inferInstance,
    b.stored.length, b.scheme, ?_⟩
  intro M hM
  obtain ⟨s,_,⟨r,hr⟩,hall⟩ := b.correct M (orders M hM)
  obtain ⟨act,hreg⟩ := hall r hr
  refine ⟨b.marks M s r, fun v => record b.stored M r v.val, r,
    b.realizes s hreg, ?_, act, fun _ _ h => record_before h⟩
  intro x y he
  apply Subtype.ext
  exact sep M hM r act x.val x.property y.val y.property
    (same_sub (record_same b.closed he) (fun _ h => sub h))

end Seese.Term
