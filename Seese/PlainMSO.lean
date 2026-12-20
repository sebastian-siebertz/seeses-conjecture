module

public import Seese.Activation

/-! A translation to ordinary finite MSO syntax.

The two natural numbers count free element and set variables, respectively.
In either sort, the next quantifier binds slot zero and shifts the other
slots up by one. No constructor imports another language or takes a
renaming as an argument. -/

@[expose] public section

namespace Seese

inductive PlainMSO : ℕ → ℕ → Type where
  | eq {m n} : Fin m → Fin m → PlainMSO m n
  | col {m n} : Fin m → PlainMSO m n
  | entry {m n} : Fin m → Fin m → PlainMSO m n
  | mem {m n} : Fin m → Fin n → PlainMSO m n
  | neg {m n} : PlainMSO m n → PlainMSO m n
  | conj {m n} : PlainMSO m n → PlainMSO m n → PlainMSO m n
  | ex {m n} : PlainMSO (m+1) n → PlainMSO m n
  | exSet {m n} : PlainMSO m (n+1) → PlainMSO m n

variable {V S : Type} {m n k a b : ℕ}

/-- The four atoms use only equality, the column predicate, matrix entries
    and membership. Set quantifiers range over all subsets of the domain. -/
def PlainMSO.holds {m n : ℕ} (φ : PlainMSO m n) (M : RowMatrix)
    (v : Fin m → M.B) (s : Fin n → Set M.B) : Prop :=
  match φ with
  | .eq x y => v x = v y
  | .col x => v x ∈ M.V
  | .entry x y => M.E (v x) (v y)
  | .mem x c => v x ∈ s c
  | .neg ψ => ¬ ψ.holds M v s
  | .conj ψ θ => ψ.holds M v s ∧ θ.holds M v s
  | .ex ψ => ∃ x, ψ.holds M (prepend x v) s
  | .exSet ψ => ∃ A, ψ.holds M v (prepend A s)

/-- First eliminate an FO subformula. A unary predicate stands for one of
    the current set variables. -/
def FO.toPlain {k m a b : ℕ} (φ : FO k m) (f : Fin m → Fin a) (g : Fin k → Fin b) : PlainMSO a b :=
  match φ with
  | .equal i j => .eq (f i) (f j)
  | .column i => .col (f i)
  | .entry i j => .entry (f i) (f j)
  | .marked c i => .mem (f i) (g c)
  | .neg ψ => .neg (ψ.toPlain f g)
  | .conj ψ θ => .conj (ψ.toPlain f g) (θ.toPlain f g)
  | .ex ψ => .ex (ψ.toPlain (prepend 0 (Fin.succ ∘ f)) g)

theorem FO.toPlain_holds (φ : FO k m) (f : Fin m → Fin a) (g : Fin k → Fin b)
    (M : RowMatrix) (v : Fin a → M.B) (s : Fin b → Set M.B) :
    (φ.toPlain f g).holds M v s ↔ φ.holds M (s ∘ g) (v ∘ f) := by
  induction φ generalizing a with
  | equal | column | entry | marked => rfl
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex ψ ih =>
    rw [toPlain, PlainMSO.holds, FO.holds]
    apply exists_congr
    intro x
    rw [ih]
    have eq : prepend x v ∘ prepend 0 (Fin.succ ∘ f) = prepend x (v ∘ f) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [prepend]
    rw [eq]

/-- Compile while assigning a slot to each free variable. Renamings are
    absorbed by composition and leave no node in the resulting syntax. -/
def MSO.toPlain {V S : Type} {m n : ℕ} (φ : MSO V S) (f : V → Fin m) (g : S → Fin n) : PlainMSO m n :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .col x => .col (f x)
  | .entry x y => .entry (f x) (f y)
  | .mem x c => .mem (f x) (g c)
  | .neg ψ => .neg (ψ.toPlain f g)
  | .conj ψ θ => .conj (ψ.toPlain f g) (θ.toPlain f g)
  | .ex ψ => .ex (ψ.toPlain (bindOne 0 (Fin.succ ∘ f)) g)
  | .exSet ψ => .exSet (ψ.toPlain f (bindOne 0 (Fin.succ ∘ g)))
  | .rename ψ u w => ψ.toPlain (f ∘ u) (g ∘ w)
  | .fo ψ u w => ψ.toPlain (f ∘ u) (g ∘ w)

private theorem bind_comp {D : Type} (x : D) (v : Fin m → D) (f : V → Fin m) :
    prepend x v ∘ bindOne 0 (Fin.succ ∘ f) = bindOne x (v ∘ f) := by
  funext i
  cases i <;> simp [prepend, bindOne]

theorem MSO.toPlain_holds (φ : MSO V S) (f : V → Fin m) (g : S → Fin n)
    (M : RowMatrix) (v : Fin m → M.B) (s : Fin n → Set M.B) :
    (φ.toPlain f g).holds M v s ↔ φ.holds M (v ∘ f) (s ∘ g) := by
  induction φ generalizing m n with
  | eq | col | entry | mem => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex ψ ih =>
    rw [toPlain, PlainMSO.holds, MSO.holds]
    apply exists_congr
    intro x
    rw [ih, bind_comp]
  | exSet ψ ih =>
    rw [toPlain, PlainMSO.holds, MSO.holds]
    apply exists_congr
    intro x
    rw [ih, bind_comp]
  | rename _ u w ih => exact ih (f ∘ u) (g ∘ w) v s
  | fo ψ u w => exact ψ.toPlain_holds (f ∘ u) (g ∘ w) M v s

/-- In particular, in any finite context one formula works for all matrices
    and all assignments to the original names. -/
theorem MSO.exists_plain (φ : MSO V S) [Finite V] [Finite S] :
    ∃ (m n : ℕ) (f : V ≃ Fin m) (g : S ≃ Fin n) (ψ : PlainMSO m n),
      ∀ (M : RowMatrix) (v : V → M.B) (s : S → Set M.B),
        ψ.holds M (v ∘ f.symm) (s ∘ g.symm) ↔ φ.holds M v s := by
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin S
  refine ⟨m, n, f, g, φ.toPlain f g, ?_⟩
  intro M v s
  rw [MSO.toPlain_holds]
  simp [Function.comp_def]

/-- Conversely, attach names to the slots of a finite formula. -/
def PlainMSO.named {V S : Type} {m n : ℕ} (φ : PlainMSO m n)
    (f : Fin m → V) (g : Fin n → S) : MSO V S :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .col x => .col (f x)
  | .entry x y => .entry (f x) (f y)
  | .mem x c => .mem (f x) (g c)
  | .neg ψ => .neg (ψ.named f g)
  | .conj ψ θ => .conj (ψ.named f g) (θ.named f g)
  | .ex ψ => .ex (ψ.named (prepend none (some ∘ f)) g)
  | .exSet ψ => .exSet (ψ.named f (prepend none (some ∘ g)))

private theorem prepend_comp {D : Type} (x : D) (v : V → D) (f : Fin m → V) :
    bindOne x v ∘ prepend none (some ∘ f) = prepend x (v ∘ f) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [prepend, bindOne]

theorem PlainMSO.named_holds (φ : PlainMSO m n) (f : Fin m → V) (g : Fin n → S)
    (M : RowMatrix) (v : V → M.B) (s : S → Set M.B) :
    (φ.named f g).holds M v s ↔ φ.holds M (v ∘ f) (s ∘ g) := by
  induction φ generalizing V S with
  | eq | col | entry | mem => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex ψ ih =>
    rw [named, MSO.holds, PlainMSO.holds]
    apply exists_congr
    intro x
    rw [ih, prepend_comp]
  | exSet ψ ih =>
    rw [named, MSO.holds, PlainMSO.holds]
    apply exists_congr
    intro x
    rw [ih, prepend_comp]

/-- A scheme with exactly n unary marks, c colors and k tuple positions.
    A color formula has one free vertex and an entry formula has two. -/
structure PlainScheme (n c k : ℕ) where
  color : Fin c → PlainMSO 1 n
  entry : Fin k → PlainMSO 2 n

variable {L C : Type} {c : ℕ}

/-- Slot zero holds the target. Slot one, when present, holds a prospective
    tuple entry. The formulas have no order relation. -/
def PlainScheme.Realizes (σ : PlainScheme n c k) (M : RowMatrix)
    (s : Fin n → Set M.B) (d : M.V → Fin c × List M.B) : Prop :=
  ∀ v : M.V, (d v).2.length ≤ k ∧
    (∀ i, (σ.color i).holds M (fun _ => v.val) s ↔ (d v).1 = i) ∧
    (∀ (i : Fin k) (y : M.B),
      (σ.entry i).holds M (fun j => if j = 0 then v.val else y) s ↔
        (d v).2[i.val]? = some y)

def PlainScheme.Works (σ : PlainScheme n c k) (M : RowMatrix) : Prop :=
  ∃ (s : Fin n → Set M.B) (d : M.V → Fin c × List M.B) (r : M.B → ℕ),
    σ.Realizes M s d ∧ Function.Injective d ∧ M.ActivationOrder r ∧
      ∀ v : M.V, ∀ y ∈ (d v).2, r y < r v.val

/-- All bounds and formulas are chosen before the input matrix. -/
def PlainDescriptions (𝓜 : Set RowMatrix) : Prop :=
  ∃ (n c k : ℕ) (σ : PlainScheme n c k), ∀ M ∈ 𝓜, σ.Works M

/-- Enumerate mark names and colors once, and compile all the formulas
    using these common enumerations. -/
def Scheme.toPlain (σ : Scheme L C k) (g : L ≃ Fin n) (e : C ≃ Fin c) :
    PlainScheme n c k where
  color := fun i => (σ.color (e.symm i)).toPlain (fun _ => 0) g
  entry := fun i => (σ.entry i).toPlain (fun b => if b then 1 else 0) g

theorem Scheme.Realizes.toPlain {σ : Scheme L C k} {M : RowMatrix} {s : L → Set M.B}
    {d : M.V → C × List M.B} (h : σ.Realizes M s d) (g : L ≃ Fin n) (e : C ≃ Fin c) :
    (σ.toPlain g e).Realizes M (s ∘ g.symm) (fun v => (e (d v).1, (d v).2)) := by
  intro v
  obtain ⟨len, col, entry⟩ := h v
  have eq : (s ∘ g.symm) ∘ g = s := by funext i; simp
  refine ⟨len, ?_, ?_⟩
  · intro i
    simp only [Scheme.toPlain, MSO.toPlain_holds, eq]
    change (σ.color _).holds M (fun _ => v.val) s ↔ e (d v).1 = i
    rw [col, e.eq_symm_apply]
  · intro i y
    have slots : (fun j : Fin 2 => if j = 0 then v.val else y) ∘
        (fun b : Bool => if b then 1 else 0) = (fun b : Bool => if b then y else v.val) := by
      funext b
      cases b <;> rfl
    simp only [Scheme.toPlain, MSO.toPlain_holds, eq, slots]
    exact entry i y

theorem Scheme.Works.toPlain {σ : Scheme L C k} {M : RowMatrix}
    (h : σ.Works M) (g : L ≃ Fin n) (e : C ≃ Fin c) :
    (σ.toPlain g e).Works M := by
  obtain ⟨s, d, r, real, inj, act, earlier⟩ := h
  refine ⟨_, _, r, real.toPlain g e, ?_, act, earlier⟩
  intro x y he
  exact inj (Prod.ext (e.injective (congrArg Prod.fst he)) (Prod.mk.inj he).2)

theorem UniformDescriptions.toPlain {𝓜 : Set RowMatrix} (h : UniformDescriptions 𝓜) :
    PlainDescriptions 𝓜 := by
  obtain ⟨L, C, hL, hC, k, σ, work⟩ := h
  obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin L
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  exact ⟨n, c, k, σ.toPlain g e, fun M hm => (work M hm).toPlain g e⟩

/-- Re-express a finite scheme in the named notation with the same mark
    and color indices. -/
def PlainScheme.named (σ : PlainScheme n c k) : Scheme (Fin n) (Fin c) k where
  color := fun i => (σ.color i).named (fun _ => ()) id
  entry := fun i => (σ.entry i).named (fun j => decide (j ≠ 0)) id

theorem PlainScheme.Works.named {σ : PlainScheme n c k} {M : RowMatrix} (h : σ.Works M) :
    σ.named.Works M := by
  obtain ⟨s, d, r, real, inj, act, earlier⟩ := h
  refine ⟨s, d, r, ?_, inj, act, earlier⟩
  intro v
  obtain ⟨len, col, entry⟩ := real v
  refine ⟨len, ?_, ?_⟩
  · intro i
    exact (PlainMSO.named_holds _ _ _ _ _ _).trans (col i)
  · intro i y
    have slots : (fun b : Bool => if b then y else v.val) ∘
        (fun j : Fin 2 => decide (j ≠ 0)) = (fun j : Fin 2 => if j = 0 then v.val else y) := by
      funext j
      by_cases hj : j = 0 <;> simp [hj]
    simp only [PlainScheme.named, PlainMSO.named_holds, slots, Function.comp_id]
    exact entry i y

theorem PlainDescriptions.uniform {𝓜 : Set RowMatrix} (h : PlainDescriptions 𝓜) :
    UniformDescriptions 𝓜 := by
  obtain ⟨n, c, k, σ, work⟩ := h
  exact ⟨Fin n, Fin c, .intro (Equiv.refl _), .intro (Equiv.refl _), k, σ.named,
    fun M hm => (work M hm).named⟩

theorem uniform_iff_plain {𝓜 : Set RowMatrix} :
    UniformDescriptions 𝓜 ↔ PlainDescriptions 𝓜 :=
  ⟨UniformDescriptions.toPlain, PlainDescriptions.uniform⟩

/-- The formulation with ordinary formulas has the same hypotheses,
    including the requirement of one witnessing order per matrix. -/
theorem theorem13_iff_plain :
    Theorem13 ↔ ∀ 𝓜 : Set RowMatrix, MonadicallyDependent 𝓜 →
      (∀ M ∈ 𝓜, ∃ r, M.ActivationOrder r) → PlainDescriptions 𝓜 := by
  exact ⟨fun h C hC ha => (h C hC ha).toPlain, fun h C hC ha => (h C hC ha).uniform⟩

end Seese
