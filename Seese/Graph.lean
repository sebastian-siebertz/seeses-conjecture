module

public import Seese.MSO
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Option

/-! The finite simple graphs and one-copy MSO formulas of Theorem 1. -/

@[expose] public section

namespace Seese

structure Graph where
  B : Type
  finiteVertices : Finite B
  E : B → B → Prop
  symm : ∀ {x y}, E x y → E y x
  loopless : ∀ x, ¬ E x x

attribute [instance] Graph.finiteVertices

def Graph.asMatrix (G : Graph) : RowMatrix where
  B := G.B
  finiteRows := G.finiteVertices
  V := Set.univ
  E := G.E
  entry_col := fun _ _ _ => Set.mem_univ _

def Graph.matrix (G : Graph) (X V : Set G.B) : RowMatrix where
  B := ↥(X ∪ V)
  finiteRows := inferInstance
  V := {v | v.val ∈ V}
  E := fun y v => G.E y.val v.val ∧ v.val ∈ V
  entry_col := fun _ _ h => h.2

abbrev GraphFormula (L : Type) := MSO Bool L

def GraphFormula.eval {L : Type} (φ : GraphFormula L) (G : Graph)
    (s : L → Set G.B) (x y : G.B) : Prop :=
  φ.holds G.asMatrix (fun b => if b then y else x) s

/-- The selected domain can be named by a further mark. -/
def GraphUniversal (C : Set Graph) : Prop :=
  ∃ (L : Type) (_ : Finite L) (φ : GraphFormula L),
    ∀ (n : ℕ) (E : Fin n → Fin n → Prop), (∀ i, ¬ E i i) → (∀ i j, E i j → E j i) →
      ∃ G ∈ C, ∃ (s : L → Set G.B) (f : Fin n → G.B), Function.Injective f ∧
        ∀ i j, E i j ↔ GraphFormula.eval φ G s (f i) (f j)

end Seese
