module

public import Seese.Graph

/-! Section 4. A matching is defined exactly on the chosen endpoint sets.
Its pairs need not be edges of the graph. -/

@[expose] public section

namespace Seese

def AtLeast {B : Type} (X : Set B) (n : ℕ) : Prop :=
  ∃ f : Fin n → B, Function.Injective f ∧ ∀ i, f i ∈ X

theorem AtLeast.mono {B : Type} {X : Set B} {n k : ℕ} (h : AtLeast X n)
    (le : k ≤ n) : AtLeast X k := by
  obtain ⟨f,hf,hx⟩ := h
  refine ⟨fun i => f (Fin.castLE le i),?_,fun i => hx _⟩
  intro i j eq
  exact Fin.ext (congrArg (fun x : Fin n => x.val) (hf eq))

theorem AtLeast.subset {B : Type} {X Y : Set B} {n : ℕ} (h : AtLeast X n)
    (hXY : X ⊆ Y) : AtLeast Y n := by
  obtain ⟨f,hf,hx⟩ := h
  exact ⟨f,hf,fun i => hXY (hx i)⟩

def Available {L : Type} (φ : GraphFormula L) (G : Graph) (X Y : Set G.B) (h : ℕ) : Prop :=
  ∃ (s : L → Set G.B) (u v : Fin h → G.B), Function.Injective u ∧ Function.Injective v ∧
    (∀ i, u i ∈ X) ∧ (∀ i, v i ∈ Y) ∧ ∀ i j, GraphFormula.eval φ G s (u i) (v j) ↔ i = j

theorem Available.subset {L : Type} {φ : GraphFormula L} {G : Graph}
    {X Y P Q : Set G.B} {n : ℕ} (h : Available φ G X Y n)
    (hXP : X ⊆ P) (hYQ : Y ⊆ Q) : Available φ G P Q n := by
  obtain ⟨s,u,v,hu,hv,hx,hy,eq⟩ := h
  exact ⟨s,u,v,hu,hv,fun i => hXP (hx i),fun i => hYQ (hy i),eq⟩

def HasMatches (C : Set Graph) : Prop :=
  ∃ (L : Type) (_ : Finite L) (φ : GraphFormula L) (s : ℕ → ℕ),
    ∀ N, ∃ G ∈ C, ∃ P Q : Set G.B, Disjoint P Q ∧ AtLeast P N ∧ AtLeast Q N ∧
      ∀ h, 0 < h → ∀ X ⊆ P, ∀ Y ⊆ Q,
        AtLeast X (s h) → AtLeast Y (s h) → Available φ G X Y h

end Seese
