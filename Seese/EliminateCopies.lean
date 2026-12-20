module

public import Seese.CountingOrder
public import Seese.Quantifiers

/-! Eliminating copies for universal graph classes. The vertex coloring
lemma used here has a direct proof by iterated lexicographic products. -/

@[expose] public section

namespace Seese

namespace EliminateCopies

/-- Replace each vertex of F by a block inducing H, and join distinct
blocks according to F. -/
def blocks (F H : Graph) : Graph where
  B := F.B × H.B
  finiteVertices := inferInstance
  E x y := F.E x.1 y.1 ∨ (x.1 = y.1 ∧ H.E x.2 y.2)
  symm := by
    rintro x y (h | ⟨eq,h⟩)
    · exact Or.inl (F.symm h)
    · exact Or.inr ⟨eq.symm,H.symm h⟩
  loopless := by
    rintro x (h | ⟨_,h⟩)
    · exact F.loopless _ h
    · exact H.loopless _ h

/-- Folkman's vertex coloring lemma. A one-vertex graph has no coloring
with zero colors. For the induction, take one vertex of the last color
from each block, or use a block which avoids that color. -/
theorem folkman (F : Graph) (c : ℕ) :
    ∃ H : Graph, ∀ χ : H.B → Fin c,
      ∃ (i : Fin c) (u : F.B → H.B), Function.Injective u ∧
        (∀ x, χ (u x) = i) ∧ (∀ x y, F.E x y ↔ H.E (u x) (u y)) := by
  classical
  induction c with
  | zero =>
    let point : Graph := ⟨Unit, inferInstance, fun _ _ => False, fun h => h, fun _ => id⟩
    exact ⟨point, fun χ => Fin.elim0 (χ ())⟩
  | succ c ih =>
    obtain ⟨H, sub⟩ := ih
    refine ⟨blocks F H, ?_⟩
    intro χ
    by_cases all : ∀ x : F.B, ∃ y : H.B, χ (x,y) = Fin.last c
    · choose t ht using all
      refine ⟨Fin.last c, fun x => (x,t x), fun _ _ h => congrArg Prod.fst h, ht, ?_⟩
      intro x y
      change F.E x y ↔ F.E x y ∨ (x = y ∧ H.E (t x) (t y))
      refine ⟨Or.inl, ?_⟩
      rintro (h | ⟨rfl,h⟩)
      · exact h
      · exact (H.loopless _ h).elim
    · obtain ⟨x, missing⟩ := not_forall.mp all
      have lt (y : H.B) : (χ (x,y)).val < c := by
        have ne : (χ (x,y)).val ≠ c :=
          fun e => missing ⟨y, Fin.ext e⟩
        have le := (χ (x,y)).isLt
        omega
      let χ' : H.B → Fin c := fun y => ⟨_, lt y⟩
      obtain ⟨i,u,inj,color,induced⟩ := sub χ'
      refine ⟨i.castSucc, fun z => (x,u z), fun _ _ h => inj (congrArg Prod.snd h), ?_, ?_⟩
      · intro z
        have eq := congrArg Fin.val (color z)
        exact Fin.ext eq
      · intro z w
        change F.E z w ↔ F.E x x ∨ (x = x ∧ H.E (u z) (u w))
        simp [F.loopless x,induced z w]

variable {c k : ℕ}

/-- The extra colors specify which copy is used. Because all
representatives have the same index, only diagonal cases occur. -/
def edge (τ : CopyTransduction PlainMSO k c) : GraphFormula (Fin c ⊕ Fin k) :=
  .orFin fun i => .conj (.mem false (.inl i))
    ((τ.edge i i).named (fun j => decide (j ≠ 0)) Sum.inr)

def marks {B : Type} (i : Fin c) (s : Fin k → Set B) : Fin c ⊕ Fin k → Set B :=
  Sum.elim (fun j => {_x | j = i}) s

theorem edge_iff (τ : CopyTransduction PlainMSO k c)
    (G : Graph) (i : Fin c) (s : Fin k → Set G.B) (x y : G.B) :
    GraphFormula.eval (edge τ) G (marks i s) x y ↔
      (τ.edge i i).joins G s x y := by
  let v : Bool → G.asMatrix.B := fun b => if b then y else x
  have slots : v ∘ (fun j : Fin 2 => decide (j ≠ 0)) =
      fun j : Fin 2 => if j = 0 then x else y := by
    funext j
    by_cases h : j = 0 <;> simp [h,v] <;> rfl
  change (edge τ).holds G.asMatrix v (marks i s) ↔ _
  rw [edge,MSO.orFin_iff]
  change (∃ j, j = i ∧
    ((τ.edge j j).named (fun a => decide (a ≠ 0)) Sum.inr).holds
      G.asMatrix v (marks i s)) ↔ _
  rw [exists_eq_left,PlainMSO.named_holds,slots]
  rfl

end EliminateCopies

open EliminateCopies in
/-- Lemma 8. Produce the larger graph H and color each output vertex by
its copy index. On a monochromatic induced copy of F the projection onto
the input vertices is injective. A last unary mark selects its image. -/
theorem copies_eliminated {C : Set Graph} (h : MSOBelow Set.univ C) : TransducesAll C := by
  obtain ⟨k,c,τ,works⟩ := h
  obtain ⟨m,⟨idx⟩⟩ := Finite.exists_equiv_fin (Fin c ⊕ Fin k)
  refine ⟨m+1,GraphFormula.transduction (edge τ) idx,?_⟩
  intro F
  obtain ⟨H,ramsey⟩ := folkman F c
  obtain ⟨G,hG,s,_,f,inj,_,adj⟩ := works H (Set.mem_univ _)
  obtain ⟨i,u,iu,mono,induced⟩ := ramsey (fun z => (f z).1)
  let a : F.B → G.B := fun x => (f (u x)).2
  have ia : Function.Injective a := by
    intro x y eq
    exact iu (inj (Prod.ext ((mono x).trans (mono y).symm) eq))
  refine ⟨G,hG,GraphFormula.realizes (edge τ) idx F G (marks i s) a ia ?_⟩
  intro x y
  rw [edge_iff, induced, adj, mono x, mono y]
  rfl

end Seese

#print axioms Seese.copies_eliminated
