module

public import Seese.CliqueWidth
public import Mathlib.Data.Set.Card

/-! Two finite sequences of operations on clique expressions. We join
    selected pairs of labels, and move all current labels to unused labels. -/

@[expose] public section

namespace Seese.Expression

variable {B : Type} {K : ℕ} {S : Set B} {f : B → Fin K} {R : B → B → Prop}

theorem joinPairs (base : Expression K S f R) (Q : Set (Fin K × Fin K))
    (diff : ∀ i j, (i,j) ∈ Q → i ≠ j) :
    Expression K S f (fun x y => R x y ∨
      (x ∈ S ∧ y ∈ S ∧ ((f x,f y) ∈ Q ∨ (f y,f x) ∈ Q))) := by
  induction Q, Set.toFinite Q using Set.Finite.induction_on with
  | empty => simpa
  | @insert p Q _ _ ih =>
    obtain ⟨i,j⟩ := p
    have old := ih (fun a b hab => diff a b (Set.mem_insert_of_mem _ hab))
    have step := old.join i j (diff i j (Set.mem_insert _ Q))
    convert step using 1
    funext x y
    apply propext
    simp only [Set.mem_insert_iff,Prod.mk.injEq]
    grind

theorem joinAll (base : Expression K S f R) (cross : Fin K → Fin K → Prop)
    (diff : ∀ i j, cross i j → i ≠ j) :
    Expression K S f (fun x y => R x y ∨
      (x ∈ S ∧ y ∈ S ∧ (cross (f x) (f y) ∨ cross (f y) (f x)))) :=
  base.joinPairs {p | cross p.1 p.2} diff

theorem move (base : Expression K S f R) (g : B → Fin K)
    (uniform : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y)
    (fresh : ∀ x ∈ S, ∀ y ∈ S, f x ≠ g y) :
    ∃ h, Expression K S h R ∧ ∀ x ∈ S, h x = g x := by
  classical
  have moveSome (Q : Set (Fin K)) : ∃ h, Expression K S h R ∧
      ∀ x ∈ S, h x = if f x ∈ Q then g x else f x := by
    induction Q, Set.toFinite Q using Set.Finite.induction_on with
    | empty => exact ⟨f,base,by simp⟩
    | @insert i Q hi _ ih =>
      obtain ⟨h,old,labels⟩ := ih
      by_cases existsLabel : ∃ x ∈ S, f x = i
      · obtain ⟨x,hx,eq⟩ := existsLabel
        refine ⟨_, old.relabel i (g x), ?_⟩
        intro y hy
        by_cases iy : f y = i
        · have eq' := uniform x hx y hy (eq.trans iy.symm)
          simp [labels y hy,iy,hi,eq']
        have unused : g y ≠ i := fun e => fresh x hx y hy (eq.trans e.symm)
        by_cases done : f y ∈ Q <;> simp [labels y hy,iy,done,unused]
      · refine ⟨h,old,?_⟩
        intro y hy
        have ne : f y ≠ i := fun e => existsLabel ⟨y,hy,e⟩
        simpa [ne] using labels y hy
  obtain ⟨h,expr,labels⟩ := moveSome Set.univ
  exact ⟨h,expr,by simpa using labels⟩

end Seese.Expression
