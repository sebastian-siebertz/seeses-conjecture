module

public import Seese.OrderedParity
public import Seese.OrderedMinor

/-! Section 6.2. Replace the even cardinality test in the transduction
of Courcelle and Oum by the formula proved correct in OrderedParity. -/

@[expose] public section

namespace Seese

inductive ParityMSO : ℕ → ℕ → Type where
  | eq {m n} : Fin m → Fin m → ParityMSO m n
  | even {m n} : Fin n → ParityMSO m n
  | edge {m n} : Fin m → Fin m → ParityMSO m n
  | mem {m n} : Fin m → Fin n → ParityMSO m n
  | neg {m n} : ParityMSO m n → ParityMSO m n
  | conj {m n} : ParityMSO m n → ParityMSO m n → ParityMSO m n
  | ex {m n} : ParityMSO (m+1) n → ParityMSO m n
  | exSet {m n} : ParityMSO m (n+1) → ParityMSO m n


/-- Evaluate on the subgraph induced by D. A set assignment represents
its intersection with D, so we may quantify over ambient sets. -/
def ParityMSO.holds {m n : ℕ} (φ : ParityMSO m n) (G : Graph) (D : Set G.B)
    (v : Fin m → G.B) (s : Fin n → Set G.B) : Prop :=
  match φ with
  | .eq x y => v x = v y
  | .edge x y => G.E (v x) (v y)
  | .mem x c => v x ∈ s c
  | .even c => (D ∩ s c).ncard % 2 = 0
  | .neg ψ => ¬ ψ.holds G D v s
  | .conj ψ θ => ψ.holds G D v s ∧ θ.holds G D v s
  | .ex ψ => ∃ x ∈ D, ψ.holds G D (prepend x v) s
  | .exSet ψ => ∃ U, ψ.holds G D v (prepend U s)

namespace Literature

/-- Courcelle and Oum, Corollary 6.4 and Theorem 6.5(1).
The formula describes adjacency on the specified surviving vertices. -/
structure CourcelleOum : Prop where
  apply :
      ∃ (n : ℕ) (φ : ParityMSO 2 n),
        ∀ (G : Graph) (D B : Set G.B) (E : G.B → G.B → Prop),
        G.VertexMinor D B E → ∃ s, ∀ x ∈ B, ∀ y ∈ B,
          φ.holds G D (fun i => if i = 0 then x else y) s ↔ E x y

end Literature

namespace ParityMSO

def translate {m n : ℕ} {L U T : Type} (φ : ParityMSO m n) (p : GraphFormula L)
    (f : Fin m → U) (g : Fin n → T) (d : T) (o : L → T) : MSO U T :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .edge x y => .entry (f x) (f y)
  | .mem x c => .mem (f x) (g c)
  | .even c => OrderedParity.test p o d (g c)
  | .neg ψ => .neg (ψ.translate p f g d o)
  | .conj ψ θ => .conj (ψ.translate p f g d o) (θ.translate p f g d o)
  | .ex ψ => .ex (.conj (.mem none d)
      (ψ.translate p (prepend none (some ∘ f)) g d o))
  | .exSet ψ => .exSet (ψ.translate p f (prepend none (some ∘ g)) (some d) (some ∘ o))

theorem translate_iff {m n : ℕ} {L U T : Type} (φ : ParityMSO m n) (p : GraphFormula L)
    (f : Fin m → U) (g : Fin n → T) (d : T) (o : L → T)
    (G : Graph) (v : U → G.B) (s : T → Set G.B)
    (h : StrictOn (s d) (GraphFormula.eval p G (s ∘ o))) :
    (φ.translate p f g d o).holds G.asMatrix v s ↔
      φ.holds G (s d) (v ∘ f) (s ∘ g) := by
  induction φ generalizing U T with
  | eq | edge | mem => rfl
  | even i => exact OrderedParity.test_eval p o d (g i) G v s h
  | neg _ ih => exact not_congr (ih _ _ _ _ _ _ h)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _ _ _ h) (ih' _ _ _ _ _ _ h)
  | ex ψ ih =>
    simp only [translate,MSO.holds,holds]
    apply exists_congr
    intro x
    refine and_congr Iff.rfl ?_
    have he : bindOne x v ∘ prepend none (some ∘ f) = prepend x (v ∘ f) := by
      funext i; cases i using Fin.cases <;> rfl
    erw [ih _ _ _ _ _ _ h,he]
    rfl
  | exSet ψ ih =>
    simp only [translate,MSO.holds,holds]
    apply exists_congr
    intro A
    have he : bindOne A s ∘ prepend none (some ∘ g) = prepend A (s ∘ g) := by
      funext i; cases i using Fin.cases <;> rfl
    exact (ih f (prepend none (some ∘ g)) (some d) (some ∘ o) v (bindOne A s) h).trans
      (by erw [he]; rfl)

end ParityMSO

theorem orderedMinor (co : Literature.CourcelleOum) : OrderedMinor := by
  intro L _ p
  obtain ⟨n,φ,hφ⟩ := co.apply
  let T := Option (Fin n ⊕ L)
  let f := fun i : Fin 2 => if i = 0 then false else true
  let g : Fin n → T := some ∘ Sum.inl
  let o : L → T := some ∘ Sum.inr
  refine ⟨T,inferInstance,φ.translate p f g none o,?_⟩
  intro G D B E s hord hm
  obtain ⟨w,hw⟩ := hφ G D B E hm
  let t := bindOne D (Sum.elim w s)
  refine ⟨t,fun x hx y hy => ?_⟩
  let v : Bool → G.B := fun b => if b then y else x
  have he : v ∘ f = fun i => if i = 0 then x else y := by
    funext i
    by_cases h : i = 0 <;> simp [v,f,h]
  exact (φ.translate_iff p f g none o G v t hord).trans
    (by rw [he]; exact hw x hx y hy)

end Seese
