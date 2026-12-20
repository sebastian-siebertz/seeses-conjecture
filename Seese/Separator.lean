module

public import Seese.SeparatorLists

/-! Lemma 17. One fixed MSO formula orders V whenever the auxiliary list
    graph has a separator of size at most h. A separator can meet X and Y. -/

@[expose] public section

namespace Seese

open Forest

variable {L κ : Type} {h k : ℕ}

namespace Separator

abbrev Names (L : Type) (h : ℕ) := (L ⊕ L) ⊕ (Fin h ⊕ Fin 3)

def leftName (i : L) : Names L h := .inl (.inl i)
def rightName (i : L) : Names L h := .inl (.inr i)
def name (i : Fin 3) : Names L h := .inr (.inr i)
def lbl (i : Fin h) : Names L h := .inr (.inl i)

def rest : Pred (Names L h) := fun _ s => s (name 0) \ s (name 1)
def start : Pred (Names L h) := fun _ s => s (name 1)
def lt : Rel (Names L h) := fun _ s => LabelLt (s ∘ lbl)

def colors (f g : ListFormulas L κ k) (i : Bool × κ) : Pred (Names L h) :=
  fun G s => {x | mixedColor (s (name 2))
    (fun j y => GraphFormula.eval (f.color j) G (s ∘ leftName) y y)
    (fun j y => GraphFormula.eval (g.color j) G (s ∘ rightName) y y) i x}

def entries (f g : ListFormulas L κ k) (i : Fin k) : Rel (Names L h) :=
  fun G s => mixedEntry (s (name 2))
    (fun j => GraphFormula.eval (f.entry j) G (s ∘ leftName))
    (fun j => GraphFormula.eval (g.entry j) G (s ∘ rightName)) i

theorem rest_def : Unary (rest (L := L) (h := h)) :=
  fun _ x => (Def.mem (name 0) x).and (Def.mem (name 1) x).neg

theorem start_def : Unary (start (L := L) (h := h)) :=
  fun _ x => Def.mem (name 1) x

theorem lt_def : Binary (lt (L := L) (h := h)) := by
  intro I x y
  exact Def.finite_ex fun i : Fin h => Def.finite_ex fun j : Fin h =>
    (Def.mem (lbl (L := L) i) x).and
      ((Def.mem (lbl j) y).and (Def.const (Names L h) I (i < j)))

theorem colors_def (f g : ListFormulas L κ k) (i : Bool × κ) :
    Unary (colors (h := h) f g i) := by
  intro I x
  have side := Def.mem (name (L := L) (h := h) 2) x
  exact (side.iff (Def.const (Names L h) I (i.1 = true))).and
    ((side.and (Binary.eval (g.color i.2) rightName x x)).or
      (side.neg.and (Binary.eval (f.color i.2) leftName x x)))

theorem entries_def (f g : ListFormulas L κ k) (i : Fin k) :
    Binary (entries (h := h) f g i) := by
  intro I x y
  have side := Def.mem (name (L := L) (h := h) 2) x
  exact (side.and (Binary.eval (g.entry i) rightName x y)).or
    (side.neg.and (Binary.eval (f.entry i) leftName x y))

def valuation {B : Type} (V S A : Set B) (s t : L → Set B) (f : S → Fin h) :
    Names L h → Set B :=
  Sum.elim (Sum.elim s t) (Sum.elim (labels f) (fun i =>
    if i = 0 then V else if i = 1 then S else A))

end Separator

/-- Order S by distinct labels and use the opposite descriptions on V outside S.
    The formula depends only on the list formulas and the separator bound. -/
theorem separator_order [Finite L] [Finite κ] (h : ℕ) (f g : ListFormulas L κ k) :
    ∃ T : Type, ∃ _ : Finite T, ∃ ψ : GraphFormula T,
      ∀ G : Graph, ∀ X Y V sX sY dX dY,
      f.Gives G sX V dX → g.Gives G sY V dY →
      GoodLists V X dX → GoodLists V Y dY → Separated X Y (ListGraph V dX dY) h →
      ∃ t, StrictOn V (GraphFormula.eval ψ G t) := by
  let N := Separator.Names L h
  let incl : N → Flags N k := Sum.inl
  have u := Separator.start_def (L := L) (h := h)
  have l := Separator.lt_def (L := L) (h := h)
  obtain ⟨ψ, build⟩ := order_relative Separator.rest_def u l
    (Separator.colors_def f g) (Separator.entries_def f g)
  have joined := Binary.append (Unary.rename u incl) (Binary.rename l incl) (Binary.eval ψ id)
  obtain ⟨φ, hφ⟩ := joined.formula
  refine ⟨Flags N k, inferInstance, φ, ?_⟩
  intro G X Y V sX sY dX dY fx gy gx hy sep
  obtain ⟨S, A, ⟨b, hb⟩, left, right, split⟩ := sep
  let s := Separator.valuation V S A sX sY b
  have dis : Disjoint (V \ S) S := Set.disjoint_left.mpr fun _ h => h.2
  have ls := Separator.label_order hb
  have good := Separator.mixed gx hy left right split
  obtain ⟨t, ord⟩ := build G s (Separator.mix A dX dY) dis ls
    (Separator.read_mix (A := A) (S := S)
      (cX := fun i x => GraphFormula.eval (f.color i) G sX x x)
      (cY := fun i x => GraphFormula.eval (g.color i) G sY x x)
      (pX := fun i => GraphFormula.eval (f.entry i) G sX)
      (pY := fun i => GraphFormula.eval (g.entry i) G sY) fx gy) good
  have cover : V ⊆ S ∪ (V \ S) := by
    intro x hx
    by_cases sx : x ∈ S
    · exact .inl sx
    exact .inr ⟨hx, sx⟩
  exact ⟨Sum.elim s t, ((append_order ls ord dis).subset cover).congr
    (fun x _ y _ => hφ G (Sum.elim s t) x y)⟩

end Seese
