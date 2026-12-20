module

public import Seese.GridLines

/-! Section 4.1. A graph is read from the marked entries of the grid.
The output vertices are on its diagonal. The proof includes the last
transduction, so universality of grids is not a separate assumption. -/

@[expose] public section

namespace Seese
namespace Grid

open Match

variable {L : Type} {n : ℕ} {G : Graph}

abbrev Marks (L : Type) := Option (LineMarks L ⊕ LineMarks L)

def edge (ψ : GraphFormula L) : GraphFormula (Marks L) :=
  .ex (.conj (.mem none none)
    (.conj (applyAt (line ψ) (some false) none (some ∘ Sum.inl))
      (applyAt (line ψ) (some true) none (some ∘ Sum.inr))))

theorem edge_iff (ψ : GraphFormula L) (M : RowMatrix) (w : Marks L → Set M.B)
    (x y : M.B) :
    eval (edge ψ) M w x y ↔
      ∃ z ∈ w none, eval (line ψ) M (w ∘ some ∘ Sum.inl) x z ∧
        eval (line ψ) M (w ∘ some ∘ Sum.inr) y z := by
  exact step_iff (line ψ) M w x y

/-- The extra row and column let us handle even an empty output by using
a grid with positive side length. -/
theorem encode {p : Fin (n+1) → Fin (n+1) → G.B} (hp : Distinct p)
    {ψ : GraphFormula L} (h : Steps ψ G p) (v : Steps ψ G (transpose p))
    (E : Fin n → Fin n → Prop) :
    ∃ (w : Marks L → Set G.B) (f : Fin n → G.B), Function.Injective f ∧
      ∀ i j, E i j ↔ GraphFormula.eval (edge ψ) G w (f i) (f j) := by
  obtain ⟨r,hr⟩ := same_line hp h
  obtain ⟨c,hc⟩ := same_line hp.transpose v
  let T : Set G.B := {x | ∃ i j : Fin n, E i j ∧ p i.castSucc j.castSucc = x}
  let w := bindOne T (Sum.elim r c)
  let f := fun i : Fin n => p i.castSucc i.castSucc
  refine ⟨w,f,?_,?_⟩
  · intro i j eq
    exact Fin.castSucc_injective n (hp _ _ _ _ eq).1
  intro i j
  refine Iff.trans ?_ (edge_iff ψ G.asMatrix w _ _).symm
  change _ ↔ ∃ z ∈ T, GraphFormula.eval (line ψ) G r (f i) z ∧
    GraphFormula.eval (line ψ) G c (f j) z
  constructor
  · intro e
    exact ⟨p i.castSucc j.castSucc,⟨i,j,e,rfl⟩,
      (hr _ _ _ _).mpr rfl,(hc _ _ _ _).mpr rfl⟩
  rintro ⟨_,⟨a,b,e,rfl⟩,row,col⟩
  have ha := Fin.castSucc_injective n ((hr _ _ _ _).mp row)
  have hb := Fin.castSucc_injective n ((hc _ _ _ _).mp col)
  rw [ha,hb]
  exact e

end Grid

open Grid Match in
/-- Lemma 11. All the target sizes and all the desired adjacency matrices
use the same formula. The two orders in the Ramsey argument never enter
the MSO language. -/
theorem HasMatches.universal
    (ramsey : Literature.Ramsey) (es : Literature.ErdosSzekeres)
    {C : Set Graph} (h : HasMatches C) : GraphUniversal C := by
  obtain ⟨L,hL,φ,lists⟩ := obtain_lists ramsey es h
  refine ⟨Marks (StepMarks L),inferInstance,edge (step φ),?_⟩
  intro n E _ _
  let t := n+1
  have ht : 0 < t := Nat.succ_pos _
  obtain ⟨G,hG,s,hs,u,v,hu,hv,good⟩ := lists (t*t) (Nat.mul_pos ht ht) t
  obtain ⟨f,hf,shift⟩ := shifts good hu hv (Nat.le_of_add_right_le hs)
  obtain ⟨p,hp,r,c⟩ := both_steps (ψ := step φ) ht hf
    (fun k hk => shift k (le_trans (Nat.add_le_add_left hk _) hs))
  exact ⟨G,hG,encode hp r c E⟩

end Seese
