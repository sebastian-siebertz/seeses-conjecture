module

public import Seese.RankExpression

/-! Section 6.1. Lemma 15 from the clique-expression definition.
    We follow Oum and Seymour's splitting argument and use three palettes
    of binary vectors for the two children and their union. -/

@[expose] public section

namespace Seese

theorem Graph.width_of_no_well_linked {G : Graph} {k K : ℕ}
    (pos : 0 < k) {tag : Fin 3 × Binary.Vec k → Fin K} (inj : Function.Injective tag)
    (no : ∀ W, W.ncard = k → ¬ G.WellLinked W) : G.WidthLE K := by
  by_cases ne : (Set.univ : Set G.B).Nonempty
  · have cut : G.cut Set.univ ≤ k := by
      apply (G.rank_le_cols Set.univ _).trans
      simp
    obtain ⟨f,ef,_⟩ := Graph.built_of_no_well_linked pos inj no ne cut
      (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    have eq : G.induced Set.univ = G.E := by
      funext x y
      simp [induced]
    rw [eq] at ef
    exact .inr ⟨f,ef⟩
  exact .inl ⟨fun x => ne ⟨x,Set.mem_univ _⟩⟩

private theorem atLeast_card {B : Type} [Finite B] (W : Set B) : AtLeast W W.ncard := by
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin W
  have eq : W.ncard = m := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fin]
  rw [eq]
  exact ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
    fun i => (e.symm i).property⟩

/-- A class of unbounded cliquewidth contains arbitrarily large well-linked sets. -/
theorem wellLinked {C : Set Graph} (h : UnboundedCliqueWidth C) (n : ℕ) :
    ∃ G ∈ C, ∃ W : Set G.B, G.WellLinked W ∧ AtLeast W n := by
  classical
  by_contra fail
  obtain ⟨K,⟨tag⟩⟩ := Finite.exists_equiv_fin (Fin 3 × Binary.Vec (n+1))
  apply h
  refine ⟨K,?_⟩
  intro G hG
  apply Graph.width_of_no_well_linked (Nat.succ_pos n) tag.injective
  intro W size linked
  exact fail ⟨G,hG,W,linked,(atLeast_card W).mono (by omega)⟩

end Seese
