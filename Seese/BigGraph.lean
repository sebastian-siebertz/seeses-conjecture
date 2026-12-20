module

public import Seese.Transduction

/-! Full MSO on graphs without a finiteness assumption. Every set
quantifier ranges over the entire powerset. -/

@[expose] public section

namespace Seese

structure BigGraph where
  B : Type
  E : B → B → Prop
  symm : ∀ {x y}, E x y → E y x
  loopless : ∀ x, ¬ E x x

def Graph.big (G : Graph) : BigGraph := ⟨G.B,G.E,G.symm,G.loopless⟩

def BigGraph.induce (G : BigGraph) (D : Set G.B) : BigGraph where
  B := ↥D
  E x y := G.E x.val y.val
  symm h := G.symm h
  loopless x := G.loopless x.val

def BigGraph.restrict (G : BigGraph) (D : Set G.B) (h : D.Finite) : Graph where
  B := ↥D
  finiteVertices := h
  E x y := G.E x.val y.val
  symm h := G.symm h
  loopless x := G.loopless x.val

def finiteParts (C : Set BigGraph) : Set Graph :=
  {H | ∃ G ∈ C, ∃ D : Set G.B, ∃ h : D.Finite, H = G.restrict D h}

def PlainMSO.holdsBig {m n : ℕ} (φ : PlainMSO m n) (G : BigGraph)
    (v : Fin m → G.B) (s : Fin n → Set G.B) : Prop :=
  match φ with
  | .eq x y => v x = v y
  | .col _ => True
  | .entry x y => G.E (v x) (v y)
  | .mem x c => v x ∈ s c
  | .neg ψ => ¬ ψ.holdsBig G v s
  | .conj ψ θ => ψ.holdsBig G v s ∧ θ.holdsBig G v s
  | .ex ψ => ∃ x, ψ.holdsBig G (prepend x v) s
  | .exSet ψ => ∃ A, ψ.holdsBig G v (prepend A s)

variable {m n k : ℕ}

theorem PlainMSO.holdsBig_finite (φ : PlainMSO m n) (G : Graph)
    (v : Fin m → G.B) (s : Fin n → Set G.B) :
    φ.holdsBig G.big v s ↔ φ.holds G.asMatrix v s := by
  induction φ with
  | eq | col | entry | mem => rfl
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex _ ih | exSet _ ih => exact exists_congr fun _ => ih _ _

def PlainMSO.selectsBig (δ : PlainMSO 1 k) (G : BigGraph) (s : Fin k → Set G.B)
    (x : G.B) : Prop := δ.holdsBig G (fun _ => x) s

def PlainMSO.joinsBig (ε : PlainMSO 2 k) (G : BigGraph) (s : Fin k → Set G.B)
    (x y : G.B) : Prop := ε.holdsBig G (fun i => if i = 0 then x else y) s

structure BigTransduction (k : ℕ) where
  domain : PlainMSO 1 k
  edge : PlainMSO 2 k
  symm : ∀ G s x y, domain.selectsBig G s x → domain.selectsBig G s y →
    edge.joinsBig G s x y → edge.joinsBig G s y x
  loopless : ∀ G s x, domain.selectsBig G s x → ¬ edge.joinsBig G s x x

/-- All assignments are allowed. There is no validity test on the marks. -/
def BigTransduction.output (τ : BigTransduction k) (G : BigGraph)
    (s : Fin k → Set G.B) : BigGraph where
  B := {x : G.B // τ.domain.selectsBig G s x}
  E := fun x y => τ.edge.joinsBig G s x.val y.val
  symm := fun {x y} => τ.symm G s _ _ x.property y.property
  loopless := fun x => τ.loopless G s _ x.property


def BigTransduction.small (τ : BigTransduction k) : GraphTransduction k where
  domain := τ.domain
  edge := τ.edge
  symm G s x y hx hy he := (τ.edge.holdsBig_finite G _ _).mp
    (τ.symm G.big s x y ((τ.domain.holdsBig_finite G _ _).mpr hx)
      ((τ.domain.holdsBig_finite G _ _).mpr hy) ((τ.edge.holdsBig_finite G _ _).mpr he))
  loopless G s x hx he := τ.loopless G.big s x ((τ.domain.holdsBig_finite G _ _).mpr hx)
    ((τ.edge.holdsBig_finite G _ _).mpr he)

def BigTransduction.Produces (τ : BigTransduction k) (G : BigGraph) (s : Fin k → Set G.B)
    (H : Graph) : Prop :=
  ∃ e : H.B ≃ (τ.output G s).B, ∀ x y, H.E x y ↔ (τ.output G s).E (e x) (e y)

end Seese
