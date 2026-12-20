module

public import Seese.CountingPull

/-! Composition in both transduction orders. Since the relations permit
extra outputs, one can use fresh marks for the exact image of each copy.
This also allows the intermediate graph to be empty. -/

@[expose] public section

namespace Seese

namespace Copy

variable {q : Bool} {D C A : Set Graph}

/-- The target need only embed in the copies with the specified adjacency.
Additional vertex sets can subsequently select its exact domain. -/
def Embeds (q : Bool) (D C : Set Graph) : Prop :=
  ∃ (S : Type) (_ : Finite S) (c : ℕ) (edge : Fin c → Fin c → Form q Bool S),
    ∀ H ∈ D, ∃ G ∈ C, ∃ (s : S → Set G.B) (f : H.B → Fin c × G.B),
      Function.Injective f ∧ ∀ x y, H.E x y ↔
        (edge (f x).1 (f y).1).eval G (fun z => if z then (f y).2 else (f x).2) s

/-- Compose two embeddings. The new marks describe the marks on the
original graph, the intermediate domain, and the parts of each mark
on the intermediate graph. The copy index is a pair of indices. -/
theorem Embeds.trans (h : Embeds q D C) (h' : Embeds q C A) : Embeds q D A := by
  obtain ⟨S,hS,c,edge1,h1⟩ := h
  obtain ⟨T,hT,d,edge2,h2⟩ := h'
  obtain ⟨n,⟨idx⟩⟩ := Finite.exists_equiv_fin (Fin c × Fin d)
  let L := T ⊕ Fin d ⊕ (S × Fin d)
  let l : T → L := Sum.inl
  let dom : Fin d → L := fun i => .inr (.inl i)
  let b : S → Fin d → L := fun j i => .inr (.inr (j,i))
  let edge (i j : Fin n) : Form q Bool L :=
    (edge1 (idx.symm i).1 (idx.symm j).1).pull edge2 l dom
      (fun z => if z then (idx.symm j).2 else (idx.symm i).2) id b
  refine ⟨L,inferInstance,n,edge,?_⟩
  intro H hH
  obtain ⟨K,hK,s,f,hf,ef⟩ := h1 H hH
  obtain ⟨G,hG,t,g,hg,eg⟩ := h2 K hK
  let u : L → Set G.B :=
    Sum.elim t (Sum.elim (part g Set.univ) (fun p => part g (s p.1) p.2))
  let a (x : H.B) := (f x).2
  let r (x : H.B) := (idx ((f x).1,(g (a x)).1),(g (a x)).2)
  refine ⟨G,hG,u,r,?_,?_⟩
  · intro x y he
    have e := idx.injective (Prod.mk.inj he).1
    exact hf (Prod.ext (Prod.mk.inj e).1 (hg (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj he).2)))
  intro x y
  refine (ef x y).trans ?_
  simp only [edge,r,Equiv.symm_apply_apply]
  exact (Form.pull_eval (edge1 (f x).1 (f y).1) edge2 l dom
    (fun z => if z then (g (a y)).1 else (g (a x)).1) id b
    (fun z => if z then (g (a y)).2 else (g (a x)).2) u
    (fun z => if z then a y else a x) s hg eg (fun _ => rfl)
    (by intro z; cases z <;> rfl) (fun _ _ => rfl)).symm

/-- Adapters between a numbered syntax and the named notation. -/
structure Adapter (q : Bool) (F : ℕ → ℕ → Type) (holds : FormulaSemantics F) where
  read : ∀ {m k : ℕ} {V S : Type}, F m k → (Fin m → V) → (Fin k → S) → Form q V S
  read_eval : ∀ {m k : ℕ} {V S : Type} (φ : F m k) (f : Fin m → V) (g : Fin k → S)
    (G : Graph) (v : V → G.B) (s : S → Set G.B),
    (read φ f g).eval G v s ↔ holds φ G.asMatrix (v ∘ f) (s ∘ g)
  write : ∀ {m k : ℕ} {V S : Type}, Form q V S → (V → Fin m) → (S → Fin k) → F m k
  write_eval : ∀ {m k : ℕ} {V S : Type} (φ : Form q V S) (f : V → Fin m) (g : S → Fin k)
    (G : Graph) (v : Fin m → G.B) (s : Fin k → Set G.B),
    holds (write φ f g) G.asMatrix v s ↔ φ.eval G (v ∘ f) (s ∘ g)

def mso : Adapter false PlainMSO PlainMSO.holds where
  read := Form.fromM
  read_eval := Form.fromM_eval
  write := Form.toM
  write_eval := Form.toM_eval

def cmso : Adapter true PlainCMSO PlainCMSO.holds where
  read := Form.fromC
  read_eval := Form.fromC_eval
  write := Form.toC
  write_eval := Form.toC_eval

variable {F : ℕ → ℕ → Type} {holds : FormulaSemantics F}

theorem Adapter.embeds (ad : Adapter q F holds) (h : CopyBelow F holds D C) :
    Embeds q D C := by
  obtain ⟨k,c,τ,works⟩ := h
  let slots : Fin 2 → Bool := fun j => decide (j ≠ 0)
  refine ⟨Fin k,inferInstance,c,fun i j => ad.read (τ.edge i j) slots id,?_⟩
  intro H hH
  obtain ⟨G,hG,s,_,f,inj,_,he⟩ := works H hH
  refine ⟨G,hG,s,f,inj,?_⟩
  intro x y
  have eq : (fun z : Bool => if z then (f y).2 else (f x).2) ∘ slots =
      (fun j => if j = 0 then (f x).2 else (f y).2) := by
    funext j
    by_cases hj : j = 0 <;> simp [slots,hj]
  erw [ad.read_eval,eq]
  exact he x y

theorem Adapter.below (ad : Adapter q F holds) (h : Embeds q D C) :
    CopyBelow F holds D C := by
  obtain ⟨S,hS,c,edge,works⟩ := h
  obtain ⟨k,⟨idx⟩⟩ := Finite.exists_equiv_fin (S ⊕ Fin c)
  let allow : Form q (Fin 0) (Fin k) := Form.test True
  let dom (i : Fin c) : Form q (Fin 1) (Fin k) := .mem 0 (idx (.inr i))
  let slots : Bool → Fin 2 := fun z => if z then 1 else 0
  refine ⟨k,c,⟨ad.write allow id id,fun i => ad.write (dom i) id id,
    fun i j => ad.write (edge i j) slots (idx ∘ Sum.inl)⟩,?_⟩
  intro H hH
  obtain ⟨G,hG,s,f,inj,he⟩ := works H hH
  let t := Sum.elim s (part f Set.univ) ∘ idx.symm
  have left : t ∘ (idx ∘ Sum.inl) = s := by
    funext i
    simp [t]
  have right (i : Fin c) : t (idx (.inr i)) = part f Set.univ i := by
    simp [t]
  refine ⟨G,hG,t,?_,f,inj,?_,?_⟩
  · exact (ad.write_eval allow id id G Fin.elim0 t).mpr ((Form.test_eval _ _ _ _).mpr trivial)
  · intro i x
    refine (ad.write_eval (dom i) id id G (fun _ => x) t).trans ?_
    change x ∈ t (idx (.inr i)) ↔ _
    rw [right]
    exact ⟨fun ⟨z,_,e⟩ => ⟨z,e⟩,fun ⟨z,e⟩ => ⟨z,Set.mem_univ _,e⟩⟩
  · intro x y
    have eq : (fun j : Fin 2 => if j = 0 then (f x).2 else (f y).2) ∘ slots =
        (fun z => if z then (f y).2 else (f x).2) := by
      funext z
      cases z <;> rfl
    refine (he x y).trans ?_
    exact ((ad.write_eval (edge (f x).1 (f y).1) slots (idx ∘ Sum.inl) G
      (fun j => if j = 0 then (f x).2 else (f y).2) t).trans (by rw [left,eq])).symm

end Copy

variable {D C A : Set Graph}

theorem MSOBelow.trans (h : MSOBelow D C) (h' : MSOBelow C A) : MSOBelow D A :=
  Copy.mso.below ((Copy.mso.embeds h).trans (Copy.mso.embeds h'))

theorem CMSOBelow.trans (h : CMSOBelow D C) (h' : CMSOBelow C A) : CMSOBelow D A :=
  Copy.cmso.below ((Copy.cmso.embeds h).trans (Copy.cmso.embeds h'))

end Seese
