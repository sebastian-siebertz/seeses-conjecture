module

public import Seese.ComputableTranslation

/-! The MSO theory of a graph class and its behavior under transductions.
Decidability means algorithmic decidability in the sense of Mathlib's
`Computable`. A decision procedure is required to answer on every sentence.
Its behavior on numbers that do not code sentences is immaterial. -/

@[expose] public section

namespace Seese

def DecidableMSOTheory (C : Set Graph) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : PlainMSO 0 0, f φ.code = true ↔ InTheory C φ

/-- Decide the theory of the image by computing the code of the translated
sentence and applying the decision algorithm for the input class. -/
theorem DecidableMSOTheory.image {C : Set Graph} (h : DecidableMSOTheory C)
    {k : ℕ} (τ : GraphTransduction k) : DecidableMSOTheory (τ.image C) := by
  obtain ⟨f,hf,correct⟩ := h
  obtain ⟨r,hr,translate⟩ := τ.translate_prim
  refine ⟨f ∘ r,hf.comp hr.to_comp,?_⟩
  intro φ
  rw [Function.comp_apply,translate,correct,τ.translate_iff]

/-- Classical undecidability of the theory of all finite simple graphs,
as used in the introduction. See Courcelle and Engelfriet, Theorems 5.6
and 7.54, or the usual consequence of Trakhtenbrot's theorem. -/
axiom Literature.finiteGraphTheoryUndecidable :
  ¬ DecidableMSOTheory (Set.univ : Set Graph)

theorem TransducesAll.undecidable_of {C : Set Graph} (h : TransducesAll C)
    (undec : ¬ DecidableMSOTheory (Set.univ : Set Graph)) :
    ¬ DecidableMSOTheory C := by
  obtain ⟨k,τ,all⟩ := h
  have eq : τ.image C = Set.univ := Set.eq_univ_of_forall all
  intro hC
  have dec := hC.image τ
  rw [eq] at dec
  exact undec dec

theorem TransducesAll.undecidable {C : Set Graph} (h : TransducesAll C) :
    ¬ DecidableMSOTheory C := h.undecidable_of Literature.finiteGraphTheoryUndecidable

end Seese
