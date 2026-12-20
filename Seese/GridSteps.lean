module

public import Seese.MatchingMatrix
public import Seese.MatchingRamsey

/-! Section 4.1. Use one matching to identify the two copies and a second
matching to implement any given shift. The shift is chosen using the marks.
The formula itself does not depend on the offset or the size of the grid. -/

@[expose] public section

namespace Seese.Match

variable {L : Type} {n s : ℕ} {φ : GraphFormula L} {G : Graph}

/-- The two uses of the same formula have independent marks. One more mark
restricts the middle vertex to the overlap of their two target lists. -/
abbrev StepMarks (L : Type) := Option (L ⊕ L)

def step (φ : GraphFormula L) : GraphFormula (StepMarks L) :=
  .ex (.conj (.mem none none)
    (.conj (applyAt φ (some false) none (some ∘ Sum.inl))
      (applyAt φ (some true) none (some ∘ Sum.inr))))

theorem step_iff (φ : GraphFormula L) (M : RowMatrix) (w : StepMarks L → Set M.B)
    (x y : M.B) :
    eval (step φ) M w x y ↔
      ∃ z ∈ w none, eval φ M (w ∘ some ∘ Sum.inl) x z ∧
        eval φ M (w ∘ some ∘ Sum.inr) y z := by
  unfold step eval
  simp only [MSO.holds,applyAt_iff]
  rfl

/-- Two lists of length `n` in the same ambient list. Only pairs whose
endpoints are in the chosen lists are constrained by the matching property. -/
theorem step_lists {u v : Fin s → G.B} (good : Good φ G u v n)
    (hv : Function.Injective v) {a b : Fin n → Fin s} (ha : StrictMono a) (hb : StrictMono b) :
    ∃ w : StepMarks L → Set G.B, ∀ i j : Fin n,
      GraphFormula.eval (step φ) G w (u (a i)) (u (a j)) ↔ b i = a j := by
  obtain ⟨p,hp⟩ := good a b ha hb
  obtain ⟨q,hq⟩ := good a a ha ha
  let T := Set.range (v ∘ b) ∩ Set.range (v ∘ a)
  let w := bindOne T (Sum.elim p q)
  refine ⟨w,?_⟩
  intro i j
  refine (step_iff φ G.asMatrix w _ _).trans ?_
  change (∃ z ∈ T, GraphFormula.eval φ G p (u (a i)) z ∧
    GraphFormula.eval φ G q (u (a j)) z) ↔ _
  constructor
  · rintro ⟨z,⟨⟨k,hk⟩,⟨l,hl⟩⟩,hx,hy⟩
    rw [← hk] at hx
    rw [← hl] at hy
    rw [(hp _ _).mp hx,(hq _ _).mp hy]
    exact hv (hk.trans hl.symm)
  intro eq
  have he : v (b i) = v (a j) := congrArg v eq
  exact ⟨v (a j),⟨⟨i,he⟩,⟨j,rfl⟩⟩,he ▸ (hp i i).mpr rfl,(hq j j).mpr rfl⟩

def offset {n s : ℕ} (k : ℕ) (h : n + k ≤ s) (i : Fin n) : Fin s :=
  ⟨i.val + k,by omega⟩

theorem mono_offset {k : ℕ} (h : n + k ≤ s) : StrictMono (offset k h) :=
  fun _ _ e => Nat.add_lt_add_right e k

/-- Move a full list by `k` positions into the spare part of the second
list. Projecting through its overlap with the original list removes the
last `k` unmatched positions automatically. -/
theorem shifts {u v : Fin s → G.B} (good : Good φ G u v n)
    (hu : Function.Injective u) (hv : Function.Injective v) (h : n ≤ s) :
    ∃ f : Fin n → G.B, Function.Injective f ∧ ∀ k : ℕ, n + k ≤ s →
      ∃ w : StepMarks L → Set G.B, ∀ i j : Fin n,
        GraphFormula.eval (step φ) G w (f i) (f j) ↔ i.val + k = j.val := by
  have h₀ : n + 0 ≤ s := h
  refine ⟨u ∘ offset 0 h₀,hu.comp (mono_offset h₀).injective,?_⟩
  intro k hk
  obtain ⟨w,hw⟩ := step_lists good hv (mono_offset h₀) (mono_offset hk)
  exact ⟨w,fun i j => (hw i j).trans Fin.ext_iff⟩

end Seese.Match
