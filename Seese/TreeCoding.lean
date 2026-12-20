module

public import Seese.TreeCodingDecoder

/-! Section 10.1. Strong tree definability. The two literature inputs
are propositions, passed explicitly to the final theorem. We prove
the transfer of decidability and the evaluation of expressions. -/

@[expose] public section

namespace Seese
namespace TreeCoding

/-- Siebertz, Definable decompositions for graphs of bounded cliquewidth,
Theorem 1.1. The expression alphabet and encoder are fixed for the
whole width bound. Every accepted output must describe its input. -/
def ConstructsExpressions : Prop :=
  ∀ w : ℕ, ∃ (k : ℕ) (τ : Encoder k), τ.WellTyped ∧
    ∀ G : Graph, Nonempty G.B → G.WidthLE w →
      (∃ T, τ.Produces G T) ∧ ∀ T, τ.Produces G T → T.Explains G

/-- Backward translation for copying transductions on marked inputs.
See Courcelle and Engelfriet, Theorem 7.10 (effective version), and
Blumensath and Courcelle, Lemma 3.7. The parameter choices here are fixed.
We handle the quantification over these choices below. -/
def BackwardTranslation : Prop :=
  ∀ (k : ℕ) (τ : Encoder k), τ.WellTyped →
    ∃ (tr : PlainMSO 0 (count k) → PlainMSO 0 τ.marks) (r : ℕ → ℕ),
      Computable r ∧ (∀ φ, r φ.code = (tr φ).code) ∧
      ∀ φ G s, τ.accept.holds G.asMatrix Fin.elim0 s →
        ∀ T, τ.Gives G s T →
          ((tr φ).holds G.asMatrix Fin.elim0 s ↔ φ.holds T.M Fin.elim0 T.colors)

namespace Encoder

variable {k : ℕ} (τ : Encoder k)

/-- Require the translation to hold on every accepted coloring. -/
def guard (φ : PlainMSO 0 τ.marks) : PlainMSO 0 0 :=
  (PlainMSO.neg (.conj τ.accept (.neg φ))).close

theorem guard_iff (φ : PlainMSO 0 τ.marks) (G : Graph) :
    (τ.guard φ).holds G.asMatrix Fin.elim0 Fin.elim0 ↔
      ∀ s, τ.accept.holds G.asMatrix Fin.elim0 s → φ.holds G.asMatrix Fin.elim0 s := by
  rw [guard,PlainMSO.close_holds]
  simp only [PlainMSO.holds,not_and,not_not]

def guardCode (x : ℕ) : ℕ :=
  Code.close τ.marks (Code.node 4 τ.marks
    (Code.node 5 τ.marks τ.accept.code (Code.node 4 τ.marks x 0)) 0)

theorem guard_code (φ : PlainMSO 0 τ.marks) :
    τ.guardCode φ.code = (τ.guard φ).code :=
  Code.close_code (PlainMSO.neg (.conj τ.accept (.neg φ)))

theorem guard_prim : Primrec τ.guardCode :=
  (Code.close_prim _).comp (Code.node_prim (.const 4) (.const τ.marks)
    (Code.node_prim (.const 5) (.const τ.marks) (.const τ.accept.code)
      (Code.node_prim (.const 4) (.const τ.marks) .id (.const 0))) (.const 0))

/-- The theory of the full image is decidable. In particular we need
no algorithm for choosing one expression for each graph. -/
theorem decidable_image (hτ : τ.WellTyped) (back : BackwardTranslation)
    {C : Set Graph} (dec : DecidableMSOTheory C) : DecidableTheory (τ.image C) := by
  obtain ⟨f,hf,correct⟩ := dec
  obtain ⟨tr,r,hr,code,trans⟩ := back k τ hτ
  refine ⟨f ∘ τ.guardCode ∘ r,hf.comp (τ.guard_prim.to_comp.comp hr),?_⟩
  intro φ
  rw [Function.comp_apply,Function.comp_apply,code,τ.guard_code,correct]
  constructor
  · rintro h T ⟨G,hG,s,accepted,gives⟩
    exact (trans φ G s accepted T gives).mp ((τ.guard_iff (tr φ) G).mp (h G hG) s accepted)
  intro h G hG
  refine (τ.guard_iff (tr φ) G).mpr ?_
  intro s accepted
  obtain ⟨T,gives⟩ := hτ G s accepted
  exact (trans φ G s accepted T gives).mpr (h T ⟨G,hG,s,accepted,gives⟩)

end Encoder

/-- Every input has an encoding, every encoding decodes to that very
input up to isomorphism, and the tree class has no other members. -/
def StronglyTreeDefinable (C : Set Graph) : Prop :=
  ∃ (k : ℕ) (Ts : Set (Tree k)) (τ : Encoder k) (δ : Decoder k),
    τ.WellTyped ∧ DecidableTheory Ts ∧
    (∀ G ∈ C, ∃ T ∈ Ts, τ.Produces G T) ∧
    (∀ G ∈ C, ∀ T, τ.Produces G T → T ∈ Ts ∧ G.Isomorphic (δ.output T)) ∧
    ∀ T ∈ Ts, T.Valid ∧ ∃ G ∈ C, τ.Produces G T

end TreeCoding

open TreeCoding

/-- Section 10.1, the corollary on trees. Apply the finite form of
Seese's conjecture, take all the expressions supplied at that width
and evaluate each expression by the formulas of TreeCodingDecoder. -/
theorem trees_from_literature
    (seese : ∀ C : Set Graph, DecidableMSOTheory C → ∃ k : ℕ, ∀ G ∈ C, G.WidthLE k)
    (build : TreeCoding.ConstructsExpressions) (back : TreeCoding.BackwardTranslation)
    (C : Set Graph) (ne : ∀ G ∈ C, Nonempty G.B) (dec : DecidableMSOTheory C) :
    TreeCoding.StronglyTreeDefinable C := by
  obtain ⟨w,hw⟩ := seese C dec
  obtain ⟨k,τ,hτ,works⟩ := build w
  have good (G : Graph) (hG : G ∈ C) := works G (ne G hG) (hw G hG)
  refine ⟨k,τ.image C,τ,evaluate k,hτ,τ.decidable_image hτ back dec,?_,?_,?_⟩
  · intro G hG
    obtain ⟨T,hT⟩ := (good G hG).1
    exact ⟨T,⟨G,hG,hT⟩,hT⟩
  · intro G hG T hT
    exact ⟨⟨G,hG,hT⟩,evaluate_correct ((good G hG).2 T hT)⟩
  · rintro T ⟨G,hG,hT⟩
    exact ⟨((good G hG).2 T hT).1,G,hG,hT⟩

end Seese
