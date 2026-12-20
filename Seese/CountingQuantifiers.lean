module

public import Seese.CountingSyntax

/-! Blocks of set quantifiers and counting a disjoint union by its parts. -/

@[expose] public section

namespace Seese.Copy

variable {V S I B A : Type} {q : Bool}

namespace Form

def allList (l : List I) (p : I → Form q V S) : Form q V S :=
  l.foldr (fun i r => .conj (p i) r) (.neg (.ex (.neg (.eq none none))))

theorem allList_eval (l : List I) (p : I → Form q V S) (G : Graph) (v s) :
    (allList l p).eval G v s ↔ ∀ i ∈ l, (p i).eval G v s := by
  induction l with
  | nil => simp [allList,eval]
  | cons i l ih =>
    change (conj (p i) (allList l p)).eval G v s ↔ _
    simp [eval,ih]

noncomputable def every [Fintype I] (p : I → Form q V S) : Form q V S :=
  allList Finset.univ.toList p

theorem every_eval [Fintype I] (p : I → Form q V S) (G : Graph) (v s) :
    (every p).eval G v s ↔ ∀ i, (p i).eval G v s := by
  simp [every,allList_eval]

noncomputable def anyOf [Fintype I] (p : I → Form q V S) : Form q V S :=
  .neg (every fun i => .neg (p i))

theorem anyOf_eval [Fintype I] (p : I → Form q V S) (G : Graph) (v s) :
    (anyOf p).eval G v s ↔ ∃ i, (p i).eval G v s := by
  simp [anyOf,eval,every_eval]

def exSets {S : Type} : (n : ℕ) → Form q V (Fin n ⊕ S) → Form q V S
  | 0, p => p.rename id (Sum.elim Fin.elim0 id)
  | n+1, p => .exSet (exSets (S := Option S) n (p.rename id
      (Sum.elim (Fin.cases (.inr none) Sum.inl) (fun u => .inr (some u)))))

theorem exSets_eval (n : ℕ) (p : Form q V (Fin n ⊕ S)) (G : Graph) (v s) :
    (exSets n p).eval G v s ↔ ∃ u : Fin n → Set G.B, p.eval G v (Sum.elim u s) := by
  induction n generalizing S with
  | zero =>
    have e (u : Fin 0 → Set G.B) : s ∘ Sum.elim (Fin.elim0 : Fin 0 → S) id = Sum.elim u s := by
      funext i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    simp only [exSets,eval,Function.comp_id]
    exact ⟨fun h => ⟨Fin.elim0,e _ ▸ h⟩,fun ⟨u,h⟩ => (e u).symm ▸ h⟩
  | succ n ih =>
    simp only [exSets,eval,ih,Function.comp_id]
    constructor
    · rintro ⟨x,u,h⟩
      refine ⟨prepend x u,?_⟩
      refine Eq.mp (congrArg (fun w => p.eval G v w) ?_) h
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl
    · rintro ⟨u,h⟩
      refine ⟨u 0,fun j => u j.succ,?_⟩
      refine Eq.mp (congrArg (fun w => p.eval G v w) ?_) h
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl

/-- Boolean constant without any named free variable. -/
noncomputable def test (P : Prop) : Form q V S := by
  classical
  exact if P then .neg (.ex (.neg (.eq none none))) else .ex (.neg (.eq none none))

theorem test_eval (P : Prop) (G : Graph) (v : V → G.B) (s : S → Set G.B) :
    (test (q := q) P).eval G v s ↔ P := by
  by_cases h : P <;> simp [test,h,eval]

/-- Guess a residue for each copy and check that their sum is right. -/
noncomputable def count {c : ℕ} (yes : q = true) (a : Fin c → S) (p : ℕ)
    (r : Fin (p+1)) : Form q V S := by
  classical
  letI := Fintype.ofFinite (Fin c → Fin (p+1))
  exact anyOf fun t : Fin c → Fin (p+1) =>
    .conj (test ((∑ i, (t i).val) % (p+1) = r.val))
      (every fun i => .res yes (a i) p (t i))

theorem count_eval {c : ℕ} (yes : q = true) (a : Fin c → S) (p : ℕ)
    (r : Fin (p+1)) (G : Graph) (v : V → G.B) (s : S → Set G.B) :
    (count yes a p r).eval G v s ↔ (∑ i, Nat.card ↥(s (a i))) % (p+1) = r.val := by
  simp only [count,anyOf_eval,eval,test_eval,every_eval]
  rw [Finset.sum_nat_mod]
  constructor
  · rintro ⟨t,ht,eq⟩
    simp_rw [eq]
    exact ht
  · intro h
    exact ⟨fun i => ⟨_,Nat.mod_lt (Nat.card ↥(s (a i))) (Nat.succ_pos p)⟩,h,fun _ => rfl⟩

end Form

/-- The part of the image of U in one copy. -/
def part (f : A → I × B) (U : Set A) (i : I) : Set B :=
  {x | ∃ z ∈ U, f z = (i,x)}

theorem part_mem {f : A → I × B} (inj : Function.Injective f) (U : Set A) (z : A) :
    (f z).2 ∈ part f U (f z).1 ↔ z ∈ U :=
  ⟨fun ⟨_y,hy,e⟩ => inj e ▸ hy,fun h => ⟨z,h,rfl⟩⟩

theorem part_card [Fintype I] [Finite B] {f : A → I × B} (inj : Function.Injective f)
    (U : Set A) : (∑ i, Nat.card ↥(part f U i)) = Nat.card ↥U := by
  let p : ↥U → Σ i, ↥(part f U i) :=
    fun z => ⟨(f z.val).1,(f z.val).2,z.val,z.property,rfl⟩
  have bi : Function.Bijective p := by
    constructor
    · intro x y he
      exact Subtype.ext (inj (congrArg (fun z : Σ i, ↥(part f U i) =>
        (z.1,z.2.val)) he))
    · rintro ⟨i,x,z,hz,e⟩
      refine ⟨⟨z,hz⟩,?_⟩
      simp only [p]
      generalize_proofs h
      revert h
      rw [e]
      intro h
      rfl
  rw [Nat.card_congr (Equiv.ofBijective p bi),Nat.card_sigma]

end Seese.Copy
