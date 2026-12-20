module

public import Seese.Transduction

/-! Backward translation of ordinary MSO. All vertex quantifiers are
restricted to the selected domain. A set of output vertices can be
represented by any set in the input with the required trace. -/

@[expose] public section

namespace Seese

variable {a b k m n : ℕ}

namespace PlainMSO

/-- Substitution of variable names inside the fixed domain and edge formulas. -/
def reindex {m n a b : ℕ} (φ : PlainMSO m n) (f : Fin m → Fin a) (g : Fin n → Fin b) :
    PlainMSO a b :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .col x => .col (f x)
  | .entry x y => .entry (f x) (f y)
  | .mem x c => .mem (f x) (g c)
  | .neg ψ => .neg (ψ.reindex f g)
  | .conj ψ θ => .conj (ψ.reindex f g) (θ.reindex f g)
  | .ex ψ => .ex (ψ.reindex (prepend 0 (Fin.succ ∘ f)) g)
  | .exSet ψ => .exSet (ψ.reindex f (prepend 0 (Fin.succ ∘ g)))

theorem subst_shift {A : Type} (x : A) (v : Fin a → A) (f : Fin m → Fin a) :
    prepend x v ∘ prepend 0 (Fin.succ ∘ f) = prepend x (v ∘ f) := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

theorem reindex_holds (φ : PlainMSO m n) (f : Fin m → Fin a) (g : Fin n → Fin b)
    (M : RowMatrix) (v : Fin a → M.B) (s : Fin b → Set M.B) :
    (φ.reindex f g).holds M v s ↔ φ.holds M (v ∘ f) (s ∘ g) := by
  induction φ generalizing a b with
  | eq | col | entry | mem => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex ψ ih =>
    rw [reindex,holds,holds]
    exact exists_congr fun x => by rw [ih,subst_shift]
  | exSet ψ ih =>
    rw [reindex,holds,holds]
    exact exists_congr fun x => by rw [ih,subst_shift]

/-- Bind all remaining set variables universally. -/
def close : {k : ℕ} → PlainMSO 0 k → PlainMSO 0 0
  | 0, φ => φ
  | _+1, φ => close (.neg (.exSet (.neg φ)))

theorem close_holds (φ : PlainMSO 0 k) (M : RowMatrix) :
    φ.close.holds M Fin.elim0 Fin.elim0 ↔
      ∀ s : Fin k → Set M.B, φ.holds M Fin.elim0 s := by
  induction k with
  | zero =>
    rw [close]
    exact ⟨fun h s => Subsingleton.elim Fin.elim0 s ▸ h,fun h => h _⟩
  | succ k ih =>
    rw [close,ih]
    simp only [holds,not_exists,not_not]
    constructor
    · intro h s
      have eq : prepend (s 0) (s ∘ Fin.succ) = s := by
        funext i
        cases i using Fin.cases <;> simp [prepend]
      rw [← eq]
      exact h _ _
    exact fun h _ _ => h _

end PlainMSO

namespace GraphTransduction

/-- The first n slots belong to the formula being translated. The final
k slots always stand for the parameters of the transduction. -/
def mark (n : ℕ) (i : Fin k) : Fin (k+n) := ⟨n+i.val,by omega⟩

def free (k : ℕ) (i : Fin n) : Fin (k+n) := ⟨i.val,by omega⟩

def pull (τ : GraphTransduction k) {m n : ℕ} (φ : PlainMSO m n) : PlainMSO m (k+n) :=
  match φ with
  | .eq x y => .eq x y
  | .col x => .col x
  | .entry x y => τ.edge.reindex (fun i => if i = 0 then x else y) (mark _)
  | .mem x c => .mem x (free k c)
  | .neg ψ => .neg (τ.pull ψ)
  | .conj ψ θ => .conj (τ.pull ψ) (τ.pull θ)
  | .ex ψ => .ex (.conj (τ.domain.reindex (fun _ => 0) (mark _)) (τ.pull ψ))
  | .exSet ψ => .exSet (τ.pull ψ)

def translate (τ : GraphTransduction k) (φ : PlainMSO 0 0) : PlainMSO 0 0 :=
  (τ.pull φ).close

/-- The properties of an isomorphism onto the output needed by the
induction. The range assertion is used at vertex quantifiers and
injectivity at equality atoms and set quantifiers. -/
structure Realizes (τ : GraphTransduction k) (G : Graph) (s : Fin k → Set G.B)
    (H : Graph) (f : H.B → G.B) : Prop where
  inj : Function.Injective f
  range : ∀ x, τ.domain.selects G s x ↔ ∃ z, f z = x
  adj : ∀ i j, τ.edge.joins G s (f i) (f j) ↔ H.E i j

theorem realizes_of_iso (τ : GraphTransduction k) (G : Graph) (s : Fin k → Set G.B)
    (H : Graph) (h : H.Isomorphic (τ.output G s)) :
    ∃ f, τ.Realizes G s H f := by
  obtain ⟨e,he⟩ := h
  refine ⟨fun z => (e z).val,⟨fun _ _ h => e.injective (Subtype.ext h),?_,
    fun i j => (he i j).symm⟩⟩
  intro x
  constructor
  · intro hx
    let y : (τ.output G s).B := ⟨x,hx⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩
  rintro ⟨z,rfl⟩
  exact (e z).property

theorem mark_shift {A : Type} (D : A) (u : Fin (k+n) → A) :
    prepend D u ∘ mark (k := k) (n+1) = u ∘ mark (k := k) n := by
  funext i
  have eq : mark (n+1) i = (mark n i).succ := Fin.ext (by simp [mark,Nat.add_right_comm])
  rw [Function.comp_apply,eq]
  simp [prepend]

theorem trace_shift {B A : Type} (f : A → B) (D : Set B)
    (u : Fin (k+n) → Set B) :
    (fun c : Fin (n+1) => f ⁻¹' (prepend D u (free k c))) =
      prepend (f ⁻¹' D) (fun c : Fin n => f ⁻¹' (u (free k c))) := by
  funext c
  cases c using Fin.cases with
  | zero => rfl
  | succ i =>
    have eq : free k i.succ = (free k i).succ := rfl
    rw [eq]
    simp [prepend]

theorem vertex_shift {B A : Type} (f : A → B) (x : A) (v : Fin m → A) :
    prepend (f x) (f ∘ v) = f ∘ prepend x v := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

theorem pull_iff {τ : GraphTransduction k} {G H : Graph} {s : Fin k → Set G.asMatrix.B}
    {f : H.asMatrix.B → G.asMatrix.B} (hf : τ.Realizes G s H f) (φ : PlainMSO m n) (v : Fin m → H.asMatrix.B)
    (u : Fin (k+n) → Set G.asMatrix.B) (hu : u ∘ mark n = s) :
    (τ.pull φ).holds G.asMatrix (f ∘ v) u ↔
      φ.holds H.asMatrix v (fun c => f ⁻¹' u (free k c)) := by
  induction φ with
  | eq x y => exact hf.inj.eq_iff
  | col x => exact ⟨fun _ => Set.mem_univ _,fun _ => Set.mem_univ _⟩
  | mem x c => rfl
  | neg _ ih => exact not_congr (ih v u hu)
  | conj _ _ ih ih' => exact and_congr (ih v u hu) (ih' v u hu)
  | @entry m n x y =>
    refine (τ.edge.reindex_holds _ _ G.asMatrix (f ∘ v) u).trans ?_
    have slots : (f ∘ v) ∘ (fun i : Fin 2 => if i = 0 then x else y) =
        (fun i => if i = 0 then f (v x) else f (v y)) := by
      funext i
      by_cases h : i = 0 <;> simp [h]
    rw [slots,hu]
    exact hf.adj _ _
  | @ex m n ψ ih =>
    change (∃ x : G.asMatrix.B, (τ.domain.reindex (fun _ => (0 : Fin (m+1))) (mark n)).holds
        G.asMatrix (prepend x (f ∘ v)) u ∧
        (τ.pull ψ).holds G.asMatrix (prepend x (f ∘ v)) u) ↔
      ∃ z : H.asMatrix.B, ψ.holds H.asMatrix (prepend z v) (fun c => f ⁻¹' u (free k c))
    have dom (x : G.asMatrix.B) :
        (τ.domain.reindex (fun _ => (0 : Fin (m+1))) (mark n)).holds
          G.asMatrix (prepend x (f ∘ v)) u ↔ ∃ z, f z = x := by
      refine (τ.domain.reindex_holds _ _ _ _ _).trans ?_
      rw [hu]
      exact hf.range x
    constructor
    · rintro ⟨x,hx,hψ⟩
      obtain ⟨z,rfl⟩ := (dom x).mp hx
      rw [vertex_shift] at hψ
      exact ⟨z,(ih _ _ hu).mp hψ⟩
    rintro ⟨z,hψ⟩
    refine ⟨f z,(dom _).mpr ⟨z,rfl⟩,?_⟩
    rw [vertex_shift]
    exact (ih _ _ hu).mpr hψ
  | @exSet m n ψ ih =>
    change (∃ D : Set G.asMatrix.B, (τ.pull ψ).holds G.asMatrix (f ∘ v) (prepend D u)) ↔
      ∃ A : Set H.asMatrix.B, ψ.holds H.asMatrix v (prepend A (fun c => f ⁻¹' u (free k c)))
    have eq (D : Set G.asMatrix.B) := ih v (prepend D u) ((mark_shift D u).trans hu)
    simp only [trace_shift] at eq
    constructor
    · rintro ⟨D,hD⟩
      exact ⟨_,(eq D).mp hD⟩
    rintro ⟨A,hA⟩
    refine ⟨f '' A,(eq _).mpr ?_⟩
    have inj : Function.Injective f := hf.inj
    rw [Set.preimage_image_eq _ inj]
    exact hA

/-- For sentences the assignment of the free variables is unique. -/
theorem sentence_iff (τ : GraphTransduction k) (G H : Graph)
    (s : Fin k → Set G.asMatrix.B) (h : H.Isomorphic (τ.output G s))
    (φ : PlainMSO 0 0) :
    (τ.pull φ).holds G.asMatrix Fin.elim0 s ↔ φ.holds H.asMatrix Fin.elim0 Fin.elim0 := by
  obtain ⟨f,hf⟩ := τ.realizes_of_iso G s H h
  have hu : s ∘ mark (k := k) 0 = s := by
    funext j
    rw [Function.comp_apply]
    exact congrArg s (Fin.ext (Nat.zero_add _))
  have eq := pull_iff hf φ Fin.elim0 s hu
  convert eq using 2

end GraphTransduction

def InTheory (C : Set Graph) (φ : PlainMSO 0 0) : Prop :=
  ∀ G ∈ C, φ.holds G.asMatrix Fin.elim0 Fin.elim0

/-- Backward translation for the entire image, including all isomorphic
copies of every output. -/
theorem GraphTransduction.translate_iff (τ : GraphTransduction k)
    (C : Set Graph) (φ : PlainMSO 0 0) :
    InTheory C (τ.translate φ) ↔ InTheory (τ.image C) φ := by
  constructor
  · rintro h H ⟨G,hG,s,iso⟩
    exact (τ.sentence_iff G H s iso φ).mp
      (((τ.pull φ).close_holds G.asMatrix).mp (h G hG) s)
  intro h G hG
  refine ((τ.pull φ).close_holds G.asMatrix).mpr ?_
  intro s
  let H := τ.output G s
  have iso : H.Isomorphic H := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact (τ.sentence_iff G H s iso φ).mpr (h H ⟨G,hG,s,iso⟩)

end Seese
