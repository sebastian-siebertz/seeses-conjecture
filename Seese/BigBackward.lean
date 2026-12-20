module

public import Seese.BigGraph
public import Seese.Backward

/-! The finite syntactic translation works without a finiteness hypothesis
on either the input or the output. This also supplies substitution of
formulas when composing transductions on arbitrary graphs. -/

@[expose] public section

namespace Seese

variable {a b k m n : ℕ}

namespace PlainMSO

theorem reindex_holdsBig (φ : PlainMSO m n) (f : Fin m → Fin a) (g : Fin n → Fin b)
    (M : BigGraph) (v : Fin a → M.B) (s : Fin b → Set M.B) :
    (φ.reindex f g).holdsBig M v s ↔ φ.holdsBig M (v ∘ f) (s ∘ g) := by
  induction φ generalizing a b with
  | eq | col | entry | mem => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex ψ ih =>
    rw [reindex,holdsBig,holdsBig]
    exact exists_congr fun x => by rw [ih,subst_shift]
  | exSet ψ ih =>
    rw [reindex,holdsBig,holdsBig]
    exact exists_congr fun x => by rw [ih,subst_shift]

theorem close_holdsBig (φ : PlainMSO 0 k) (M : BigGraph) :
    φ.close.holdsBig M Fin.elim0 Fin.elim0 ↔
      ∀ s : Fin k → Set M.B, φ.holdsBig M Fin.elim0 s := by
  induction k with
  | zero =>
    rw [close]
    exact ⟨fun h s => Subsingleton.elim Fin.elim0 s ▸ h,fun h => h _⟩
  | succ k ih =>
    rw [close,ih]
    simp only [holdsBig,not_exists,not_not]
    constructor
    · intro h s
      have eq : prepend (s 0) (s ∘ Fin.succ) = s := by
        funext i
        cases i using Fin.cases <;> simp [prepend]
      rw [← eq]
      exact h _ _
    exact fun h _ _ => h _

end PlainMSO

namespace BigTransduction

open GraphTransduction

/-- The properties of an isomorphism onto the output needed by the
induction. The range assertion is used at vertex quantifiers and
injectivity at equality atoms and set quantifiers. -/
structure Realizes (τ : BigTransduction k) (G : BigGraph) (s : Fin k → Set G.B)
    (H : BigGraph) (f : H.B → G.B) : Prop where
  inj : Function.Injective f
  range : ∀ x, τ.domain.selectsBig G s x ↔ ∃ z, f z = x
  adj : ∀ i j, τ.edge.joinsBig G s (f i) (f j) ↔ H.E i j

theorem Realizes.pull_iff {τ : BigTransduction k} {G H : BigGraph} {s : Fin k → Set G.B}
    {f : H.B → G.B} (hf : τ.Realizes G s H f) (φ : PlainMSO m n) (v : Fin m → H.B)
    (u : Fin (k+n) → Set G.B) (hu : u ∘ mark n = s) :
    (τ.small.pull φ).holdsBig G (f ∘ v) u ↔
      φ.holdsBig H v (fun c => f ⁻¹' u (free k c)) := by
  induction φ with
  | eq x y => exact hf.inj.eq_iff
  | col x => rfl
  | mem x c => rfl
  | neg _ ih => exact not_congr (ih v u hu)
  | conj _ _ ih ih' => exact and_congr (ih v u hu) (ih' v u hu)
  | @entry m n x y =>
    refine (τ.edge.reindex_holdsBig _ _ G (f ∘ v) u).trans ?_
    have slots : (f ∘ v) ∘ (fun i : Fin 2 => if i = 0 then x else y) =
        (fun i => if i = 0 then f (v x) else f (v y)) := by
      funext i
      by_cases h : i = 0 <;> simp [h]
    rw [slots,hu]
    exact hf.adj _ _
  | @ex m n ψ ih =>
    change (∃ x : G.B, (τ.domain.reindex (fun _ => (0 : Fin (m+1))) (mark n)).holdsBig
        G (prepend x (f ∘ v)) u ∧
        (τ.small.pull ψ).holdsBig G (prepend x (f ∘ v)) u) ↔
      ∃ z : H.B, ψ.holdsBig H (prepend z v) (fun c => f ⁻¹' u (free k c))
    have dom (x : G.B) :
        (τ.domain.reindex (fun _ => (0 : Fin (m+1))) (mark n)).holdsBig
          G (prepend x (f ∘ v)) u ↔ ∃ z, f z = x := by
      refine (τ.domain.reindex_holdsBig _ _ _ _ _).trans ?_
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
    change (∃ D : Set G.B, (τ.small.pull ψ).holdsBig G (f ∘ v) (prepend D u)) ↔
      ∃ A : Set H.B, ψ.holdsBig H v (prepend A (fun c => f ⁻¹' u (free k c)))
    have eq (D : Set G.B) := ih v (prepend D u) ((mark_shift D u).trans hu)
    simp only [trace_shift] at eq
    constructor
    · rintro ⟨D,hD⟩
      exact ⟨_,(eq D).mp hD⟩
    rintro ⟨A,hA⟩
    refine ⟨f '' A,(eq _).mpr ?_⟩
    have inj : Function.Injective f := hf.inj
    rw [Set.preimage_image_eq _ inj]
    exact hA


/-- Pull a formula over the output back to the marked input. The first
n set variables are read by taking traces on the output domain. -/
theorem pull_iff (τ : BigTransduction k) (G : BigGraph) (s : Fin k → Set G.B)
    (φ : PlainMSO m n) (v : Fin m → (τ.output G s).B)
    (u : Fin (k+n) → Set G.B) (hu : u ∘ mark n = s) :
    (τ.small.pull φ).holdsBig G (Subtype.val ∘ v) u ↔
      φ.holdsBig (τ.output G s) v (fun c => Subtype.val ⁻¹' u (free k c)) := by
  have hf : τ.Realizes G s (τ.output G s) Subtype.val := by
    refine ⟨Subtype.val_injective,?_,fun _ _ => Iff.rfl⟩
    intro x
    refine ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,?_⟩
    rintro ⟨z,rfl⟩
    exact z.property
  exact hf.pull_iff φ v u hu

theorem realizes_of_produces (τ : BigTransduction k) (G : BigGraph)
    (s : Fin k → Set G.B) (H : Graph) (h : τ.Produces G s H) :
    ∃ f, τ.Realizes G s H.big f := by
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

theorem sentence_iff (τ : BigTransduction k) (G : BigGraph) (H : Graph)
    (s : Fin k → Set G.B) (h : τ.Produces G s H) (φ : PlainMSO 0 0) :
    (τ.small.pull φ).holdsBig G Fin.elim0 s ↔ φ.holds H.asMatrix Fin.elim0 Fin.elim0 := by
  obtain ⟨f,hf⟩ := τ.realizes_of_produces G s H h
  have hu : s ∘ mark (k := k) 0 = s := by
    funext j
    rw [Function.comp_apply]
    exact congrArg s (Fin.ext (Nat.zero_add _))
  have eq := hf.pull_iff φ Fin.elim0 s hu
  refine Iff.trans ?_ (φ.holdsBig_finite H Fin.elim0 Fin.elim0)
  convert eq using 2
  exact iff_of_eq (congrArg (φ.holdsBig H.big Fin.elim0) (Subsingleton.elim _ _))

end BigTransduction
end Seese
