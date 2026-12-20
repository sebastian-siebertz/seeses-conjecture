module

public import Seese.ForestFormula

/-! Lemma 14. Two unary marks per list position suffice to encode the
    directed edges used in a depth-first traversal. The ancestor relation
    and the whole traversal order then follow by fixed MSO formulas. -/

@[expose] public section

namespace Seese.Forest

variable {B L I κ : Type} {k : ℕ}

theorem Unary.rename {S : Pred L} (h : Unary S) (f : L → I) :
    Unary (fun G s => S G (s ∘ f)) := by
  intro V x
  obtain ⟨φ, hφ⟩ := h x
  exact ⟨φ.rename id f, fun G s v => hφ G (s ∘ f) v⟩

theorem Binary.rename {R : Rel L} (h : Binary R) (f : L → I) :
    Binary (fun G s => R G (s ∘ f)) := by
  intro V x y
  obtain ⟨φ, hφ⟩ := h x y
  exact ⟨φ.rename id f, fun G s v => hφ G (s ∘ f) v⟩

def Marked (D : Set B) (p : Fin k → B → B → Prop) (s : Bool × Fin k → Set B)
    (x y : B) : Prop :=
  (x ∈ D ∧ ∃ i, p i x y ∧ x ∈ s (false, i)) ∨
    (y ∈ D ∧ ∃ i, p i y x ∧ y ∈ s (true, i))

theorem mark {D : Set B} {d : B → κ × List B} {p : Fin k → B → B → Prop}
    {c : κ → B → Prop} (h : Reads D d c p) (F : B → B → Prop)
    (edges : ∀ x y, F x y → x ∈ D ∧ y ∈ D ∧ (y ∈ (d x).2 ∨ x ∈ (d y).2)) :
    ∃ s, Marked D p s = F := by
  let s : Bool × Fin k → Set B := fun bi =>
    {x | ∃ y, p bi.2 x y ∧ if bi.1 then F y x else F x y}
  refine ⟨s, ?_⟩
  funext x y
  apply propext
  constructor
  · rintro (⟨hx, i, py, z, pz, e⟩ | ⟨hy, i, px, z, pz, e⟩)
    · obtain rfl := h.unique hx py pz
      exact e
    obtain rfl := h.unique hy px pz
    exact e
  intro f
  obtain ⟨hx, hy, e⟩ := edges x y f
  rcases e with e | e
  · obtain ⟨i, py⟩ := (h.listed hx).mpr e
    exact .inl ⟨hx, i, py, y, py, f⟩
  obtain ⟨i, px⟩ := (h.listed hy).mpr e
  exact .inr ⟨hy, i, px, x, px, f⟩

abbrev Flags (L : Type) (k : ℕ) := L ⊕ (Bool × Fin k)

variable {D S : Pred L} {R : Rel L} {c : κ → Pred L} {p : Fin k → Rel L}

def chosen (D : Pred L) (p : Fin k → Rel L) : Rel (Flags L k) :=
  fun G s => Marked (D G (s ∘ Sum.inl)) (fun i => p i G (s ∘ Sum.inl)) (s ∘ Sum.inr)

theorem Binary.chosen (u : Unary D) (hp : ∀ i, Binary (p i)) :
    Binary (Forest.chosen D p) := by
  intro V x y
  let incl : L → Flags L k := Sum.inl
  exact (((Unary.rename u incl) x).and (Def.finite_ex fun i =>
    (Binary.rename (hp i) incl x y).and (Def.mem (.inr (false, i)) x))).or
    (((Unary.rename u incl) y).and (Def.finite_ex fun i =>
      (Binary.rename (hp i) incl y x).and (Def.mem (.inr (true, i)) y)))

/-- The order on S and all list data may themselves be defined by formulas.
    We keep their marks fixed and choose only the extra flags for the traversal. -/
theorem order_relative [Finite κ] (u : Unary D) (v : Unary S) (r : Binary R)
    (hc : ∀ i, Unary (c i)) (hp : ∀ i, Binary (p i)) :
    ∃ ψ : GraphFormula (Flags L k), ∀ G : Graph, ∀ s d,
      Disjoint (D G s) (S G s) → StrictOn (S G s) (R G s) →
      Reads (D G s) d (fun i x => x ∈ c i G s) (fun i => p i G s) →
      GoodLists (D G s) (S G s) d →
      ∃ t, StrictOn (D G s) (GraphFormula.eval ψ G (Sum.elim s t)) := by
  obtain ⟨_, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  let e : κ → ℕ := fun i => (f i).val
  have ec : Function.Injective e := fun _ _ he => f.injective (Fin.ext he)
  let incl : L → Flags L k := Sum.inl
  have formula := Binary.fromLists e (Unary.rename u incl) (Unary.rename v incl)
    (Binary.chosen u hp).reach (Binary.rename r incl)
    (fun i => Unary.rename (hc i) incl) (fun i => Binary.rename (hp i) incl)
  obtain ⟨ψ, hψ⟩ := formula.formula
  refine ⟨ψ, ?_⟩
  intro G s d dis ord read good
  let E := fun x y => y ∈ (d x).2 ∨ x ∈ (d y).2
  obtain ⟨A, F, tree, hF, span, sub⟩ := dfs (D G s) E (fun _ _ h => h.symm)
  obtain ⟨t, ht⟩ := mark read F sub
  have anc : A = Relation.ReflTransGen (chosen D p G (Sum.elim s t)) := by
    change A = Relation.ReflTransGen (Marked (D G s) (fun i => p i G s) t)
    rw [ht, hF]
  rw [anc] at tree span
  have strict := from_lists tree ord dis read good ec
    (fun x dx y dy e => span x dx y dy (.inl e))
  exact ⟨t, strict.congr (fun x _ y _ => hψ G _ x y)⟩

/-- Order a disjoint set D from its descriptions and a given order on S. -/
theorem order_from_lists [Finite κ] (φ : ListFormulas L κ k) (lt : GraphFormula L)
    (dMark sMark : L) :
    ∃ ψ : GraphFormula (Flags L k), ∀ G : Graph, ∀ s d,
      Disjoint (s dMark) (s sMark) → StrictOn (s sMark) (GraphFormula.eval lt G s) →
      φ.Gives G s (s dMark) d → GoodLists (s dMark) (s sMark) d →
      ∃ t, StrictOn (s dMark) (GraphFormula.eval ψ G (Sum.elim s t)) := by
  let D : Pred L := fun _ s => s dMark
  let S : Pred L := fun _ s => s sMark
  let c : κ → Pred L := fun i G s => {x | GraphFormula.eval (φ.color i) G s x x}
  let p : Fin k → Rel L := fun i G s => GraphFormula.eval (φ.entry i) G s
  exact order_relative (D := D) (S := S) (c := c) (p := p)
    (fun _ x => Def.mem dMark x) (fun _ x => Def.mem sMark x) (Binary.eval lt id)
    (fun i _ x => Binary.eval (φ.color i) id x x)
    (fun i => Binary.eval (φ.entry i) id)

end Seese.Forest
