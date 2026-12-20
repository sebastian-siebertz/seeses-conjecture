module

public import Seese.RankLiterature
public import Seese.MatchingLiterature

/-! Section 6.1. Choose two large homogeneous sides of a well-linked set. -/

@[expose] public section

namespace Seese

theorem Graph.WellLinked.mono {G : Graph} {W W' : Set G.B}
    (h : G.WellLinked W) (hw : W' ⊆ W) : G.WellLinked W' := by
  intro U
  refine le_trans ?_ (h U)
  exact min_le_min
    (Set.ncard_le_ncard (fun _ hx => ⟨hw hx.1, hx.2⟩))
    (Set.ncard_le_ncard (fun _ hx => ⟨hw hx.1, hx.2⟩))

private theorem homogeneous_list {G : Graph} {N n : ℕ} (f : Fin N → G.B)
    (u : Fin n → Fin N) (d : Bool)
    (h : ∀ e : Fin 2 → Fin n, StrictMono e →
      (G.E (f (u (e 0))) (f (u (e 1))) ↔ d = true)) :
    G.Homogeneous (Set.range (f ∘ u)) := by
  have asc (i j : Fin n) (lt : i < j) : G.E (f (u i)) (f (u j)) ↔ d = true := by
    let e : Fin 2 → Fin n := fun a => if a = 0 then i else j
    have inc : StrictMono e := by
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 1 := by omega
      simpa [e, ha, hb] using lt
    simpa [e] using h e inc
  have allpairs (i j : Fin n) (hne : (f ∘ u) i ≠ (f ∘ u) j) :
      G.E ((f ∘ u) i) ((f ∘ u) j) ↔ d = true := by
    rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (congrArg (f ∘ u) he)) with hij | hji
    · exact asc i j hij
    exact Iff.trans ⟨G.symm, G.symm⟩ (asc j i hji)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact (allpairs i j hij).trans (allpairs a b hab).symm

theorem large_pairs
    (ramsey : Literature.Ramsey) (wl : Literature.WellLinkedCriterion)
    {C : Set Graph} (h : UnboundedCliqueWidth C) (n : ℕ) :
    ∃ G ∈ C, ∃ P Q : Set G.B, Disjoint P Q ∧ AtLeast P n ∧ AtLeast Q n ∧
      G.WellLinked (P ∪ Q) ∧ G.Homogeneous (P ∪ Q) := by
  classical
  obtain ⟨N, hr⟩ := ramsey.apply Bool 2 (n+n)
  obtain ⟨G, hG, W, hW, f, hf, hw⟩ := wl.apply h N
  obtain ⟨u, d, hu, hc⟩ := hr (fun e => decide (G.E (f (e 0)) (f (e 1))))
  have hom : G.Homogeneous (Set.range (f ∘ u)) := by
    apply homogeneous_list f u d
    intro e he
    rw [← hc e he]
    simp
  let a : Fin n → Fin (n+n) := fun i => ⟨i.val, by omega⟩
  let b : Fin n → Fin (n+n) := fun i => ⟨n + i.val, by omega⟩
  let P := Set.range (f ∘ u ∘ a)
  let Q := Set.range (f ∘ u ∘ b)
  have ss : P ∪ Q ⊆ Set.range (f ∘ u) := by
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨a i, rfl⟩
    · exact ⟨b i, rfl⟩
  have sW : P ∪ Q ⊆ W := by
    apply Set.Subset.trans ss
    rintro _ ⟨i,rfl⟩
    exact hw _
  refine ⟨G,hG,P,Q,?_,?_,?_,hW.mono sW,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,he⟩
    have eq := congrArg Fin.val (hu.injective (hf he))
    change n + j.val = i.val at eq
    omega
  · exact ⟨_, hf.comp (hu.injective.comp (show Function.Injective a from by
      intro i j eq
      have eqval := congrArg Fin.val eq
      exact Fin.ext eqval)), Set.mem_range_self⟩
  · exact ⟨_, hf.comp (hu.injective.comp (show Function.Injective b from by
      intro i j eq
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))), Set.mem_range_self⟩
  · intro x hx y hy ne i hi j hj ne'
    exact hom x (ss hx) y (ss hy) ne i (ss hi) j (ss hj) ne'

end Seese
