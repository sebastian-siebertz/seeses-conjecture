module

public import Seese.BigBackward
public import Seese.Decidability

/-! The same decision procedure reduction applies when inputs may be
infinite, provided all colorings yield finite outputs and every finite
graph occurs. -/

@[expose] public section

namespace Seese

def InBigTheory (C : Set BigGraph) (φ : PlainMSO 0 0) : Prop :=
  ∀ G ∈ C, φ.holdsBig G Fin.elim0 Fin.elim0

def DecidableBigTheory (C : Set BigGraph) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : PlainMSO 0 0, f φ.code = true ↔ InBigTheory C φ

namespace BigTransduction

variable {k : ℕ} (τ : BigTransduction k) {C : Set BigGraph}

/-- Finiteness of all outputs is needed in the reverse implication.
An arbitrary output can then be viewed as an actual finite graph. -/
theorem translate_iff (all : ∀ H : Graph, ∃ G ∈ C, ∃ s, τ.Produces G s H)
    (fin : ∀ G ∈ C, ∀ s, Finite (τ.output G s).B) (φ : PlainMSO 0 0) :
    InBigTheory C (τ.small.translate φ) ↔ InTheory Set.univ φ := by
  constructor
  · intro h H _
    obtain ⟨G,hG,s,iso⟩ := all H
    exact (τ.sentence_iff G H s iso φ).mp
      (((τ.small.pull φ).close_holdsBig G).mp (h G hG) s)
  intro h G hG
  refine ((τ.small.pull φ).close_holdsBig G).mpr ?_
  intro s
  let A := τ.output G s
  let H : Graph := ⟨A.B,fin G hG s,A.E,A.symm,A.loopless⟩
  have iso : τ.Produces G s H := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact (τ.sentence_iff G H s iso φ).mpr (h H (Set.mem_univ _))

theorem undecidable_of (all : ∀ H : Graph, ∃ G ∈ C, ∃ s, τ.Produces G s H)
    (fin : ∀ G ∈ C, ∀ s, Finite (τ.output G s).B)
    (undec : ¬ DecidableMSOTheory (Set.univ : Set Graph)) : ¬ DecidableBigTheory C := by
  rintro ⟨f,hf,correct⟩
  obtain ⟨r,hr,translate⟩ := τ.small.translate_prim
  apply undec
  refine ⟨f ∘ r,hf.comp hr.to_comp,?_⟩
  intro φ
  rw [Function.comp_apply,translate,correct,τ.translate_iff all fin]

end BigTransduction
end Seese
