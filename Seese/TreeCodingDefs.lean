module

public import Seese.Decidability
public import Seese.CliqueWidth
public import Seese.Quantifiers
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

/-! Section 10.1. A fixed alphabet describes an expression. Labels of the
tree are recorded as unary predicates: one bit for each possible initial
label, relabeling pair and pair of labels to be joined. -/

@[expose] public section

namespace Seese.TreeCoding

variable {m n k : ℕ}

abbrev Bit (k : ℕ) := Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k))

def initial (i : Fin k) : Bit k := .inl i
def change (i j : Fin k) : Bit k := .inr (.inl (i,j))
def join (i j : Fin k) : Bit k := .inr (.inr (i,j))

abbrev count (k : ℕ) := Fintype.card (Bit k)

noncomputable def index (k : ℕ) : Bit k ≃ Fin (count k) := Fintype.equivFin _

/-- The binary relation is directed from each parent to its children.
The root is the unique vertex with no parent. The column predicate is
identically true, just as on graphs. -/
structure Tree (k : ℕ) where
  M : RowMatrix
  allNodes : ∀ x, x ∈ M.V
  root : M.B
  noParent : ∀ x, ¬ M.E x root
  parent : ∀ y, y ≠ root → ∃! x, M.E x y
  connected : ∀ y, Relation.ReflTransGen M.E root y
  label : Bit k → Set M.B

noncomputable def Tree.colors (T : Tree k) : Fin (count k) → Set T.M.B :=
  T.label ∘ (index k).symm

/-- An MSO sentence in the language of labeled rooted trees can use
the label predicates as fixed set slots. -/
def Theory (C : Set (Tree k)) (φ : PlainMSO 0 (count k)) : Prop :=
  ∀ T ∈ C, φ.holds T.M Fin.elim0 T.colors

def DecidableTheory (C : Set (Tree k)) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : PlainMSO 0 (count k),
    f φ.code = true ↔ Theory C φ

/-- All copy indices are fixed before the input is given. The acceptance
sentence can reject choices of parameters. -/
structure Encoder (k : ℕ) where
  copies : ℕ
  marks : ℕ
  accept : PlainMSO 0 marks
  domain : Fin copies → PlainMSO 1 marks
  child : Fin copies → Fin copies → PlainMSO 2 marks
  color : Bit k → Fin copies → PlainMSO 1 marks

namespace Encoder

def Nodes (τ : Encoder k) (G : Graph) (s : Fin τ.marks → Set G.B) :=
  {p : Fin τ.copies × G.B // (τ.domain p.1).selects G s p.2}

/-- The output is interpreted up to isomorphism, so its vertex names
need not literally be pairs. -/
def Gives (τ : Encoder k) (G : Graph) (s : Fin τ.marks → Set G.B) (T : Tree k) : Prop :=
  ∃ e : T.M.B ≃ τ.Nodes G s,
    (∀ x y, T.M.E x y ↔
      (τ.child (e x).val.1 (e y).val.1).joins G s (e x).val.2 (e y).val.2) ∧
    (∀ a x, x ∈ T.label a ↔ (τ.color a (e x).val.1).selects G s (e x).val.2)

/-- A well-typed encoder gives a tree on each accepted coloring. -/
def WellTyped (τ : Encoder k) : Prop :=
  ∀ G s, τ.accept.holds G.asMatrix Fin.elim0 s → ∃ T, τ.Gives G s T

def Produces (τ : Encoder k) (G : Graph) (T : Tree k) : Prop :=
  ∃ s, τ.accept.holds G.asMatrix Fin.elim0 s ∧ τ.Gives G s T

def image (τ : Encoder k) (C : Set Graph) : Set (Tree k) :=
  {T | ∃ G ∈ C, τ.Produces G T}

end Encoder

/-- A parameter-free, one-copy MSO interpretation in the opposite
direction. Both formulas use only the predicates of the tree. -/
structure Decoder (k : ℕ) where
  domain : PlainMSO 1 (count k)
  edge : PlainMSO 2 (count k)
  symm : ∀ (T : Tree k) (x y : T.M.B),
    edge.holds T.M (fun i => if i = 0 then x else y) T.colors →
    edge.holds T.M (fun i => if i = 0 then y else x) T.colors
  loopless : ∀ (T : Tree k) (x : T.M.B), ¬ edge.holds T.M (fun _ => x) T.colors

def Decoder.output (δ : Decoder k) (T : Tree k) : Graph where
  B := {x : T.M.B // δ.domain.holds T.M (fun _ => x) T.colors}
  finiteVertices := by
    let _ := T.M.finiteRows
    infer_instance
  E := fun x y => δ.edge.holds T.M (fun i => if i = 0 then x.val else y.val) T.colors
  symm := fun {x y} => δ.symm T x.val y.val
  loopless := by
    intro x h
    apply δ.loopless T x.val
    simpa using h

end Seese.TreeCoding
