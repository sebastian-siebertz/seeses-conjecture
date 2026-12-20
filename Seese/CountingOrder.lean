module

public import Seese.Transduction
public import Mathlib.Data.Set.Card

/-! Section 10.2. The two transduction relations on classes of finite graphs.

Copies use separate formulas for each copy index and each pair of indices.
All these formulas are evaluated on the original input. The output domain
is the disjoint union of the selected subsets of the copies. -/

@[expose] public section

namespace Seese

/-- Ordinary finite formulas extended by tests of the cardinality of a
set variable modulo a positive integer. Negation, conjunction and both
quantifiers can enclose arbitrary combinations of counting tests. -/
inductive PlainCMSO : ℕ → ℕ → Type where
  | mso {m k} : PlainMSO m k → PlainCMSO m k
  | residue {m k} (a : Fin k) (p : ℕ) (r : Fin (p+1)) : PlainCMSO m k
  | neg {m k} : PlainCMSO m k → PlainCMSO m k
  | conj {m k} : PlainCMSO m k → PlainCMSO m k → PlainCMSO m k
  | ex {m k} : PlainCMSO (m+1) k → PlainCMSO m k
  | exSet {m k} : PlainCMSO m (k+1) → PlainCMSO m k

def PlainCMSO.holds {m k : ℕ} (φ : PlainCMSO m k) (M : RowMatrix)
    (v : Fin m → M.B) (s : Fin k → Set M.B) : Prop :=
  match φ with
  | .mso ψ => ψ.holds M v s
  | .residue a p r => Nat.card ↥(s a) % (p+1) = r.val
  | .neg ψ => ¬ ψ.holds M v s
  | .conj ψ θ => ψ.holds M v s ∧ θ.holds M v s
  | .ex ψ => ∃ x, ψ.holds M (prepend x v) s
  | .exSet ψ => ∃ A, ψ.holds M v (prepend A s)

/-- A fixed number k of unary marks and c copies. The guard determines
whether the choice of marks is allowed. -/
structure CopyTransduction (L : ℕ → ℕ → Type) (k c : ℕ) where
  guard : L 0 k
  domain : Fin c → L 1 k
  edge : Fin c → Fin c → L 2 k

abbrev FormulaSemantics (L : ℕ → ℕ → Type) :=
  ∀ {m k : ℕ}, L m k → (M : RowMatrix) → (Fin m → M.B) → (Fin k → Set M.B) → Prop

variable {L : ℕ → ℕ → Type} {k c : ℕ} {D C : Set Graph}

/-- A bijection onto the entire selected domain, preserving and reflecting
edges. If the formulas there do not give a simple graph, there is no graph
output for these marks. -/
def CopyTransduction.Realizes (τ : CopyTransduction L k c) (holds : FormulaSemantics L)
    (H G : Graph) (s : Fin k → Set G.B) : Prop :=
  holds τ.guard G.asMatrix Fin.elim0 s ∧
  ∃ f : H.B → Fin c × G.B, Function.Injective f ∧
    (∀ i x, holds (τ.domain i) G.asMatrix (fun _ => x) s ↔ ∃ z, f z = (i,x)) ∧
    ∀ x y, H.E x y ↔ holds (τ.edge (f x).1 (f y).1) G.asMatrix
      (fun j => if j = 0 then (f x).2 else (f y).2) s

/-- One transduction must cover the target class. It may have additional
outputs. The marks and the input graph can depend on the target graph. -/
def CopyBelow (L : ℕ → ℕ → Type) (holds : FormulaSemantics L) (D C : Set Graph) : Prop :=
  ∃ (k c : ℕ) (τ : CopyTransduction L k c),
    ∀ H ∈ D, ∃ G ∈ C, ∃ s, τ.Realizes holds H G s

def MSOBelow (D C : Set Graph) : Prop := CopyBelow PlainMSO PlainMSO.holds D C

def CMSOBelow (D C : Set Graph) : Prop := CopyBelow PlainCMSO PlainCMSO.holds D C

theorem mso_to_cmso (h : MSOBelow D C) : CMSOBelow D C := by
  obtain ⟨k,c,τ,works⟩ := h
  refine ⟨k,c,⟨.mso τ.guard,fun i => .mso (τ.domain i),
    fun i j => .mso (τ.edge i j)⟩,?_⟩
  exact works

theorem source_needed (h : CMSOBelow D C) :
    ∀ H ∈ D, ∃ G ∈ C, Nonempty H.B → Nonempty G.B := by
  obtain ⟨k,c,τ,works⟩ := h
  intro H hH
  obtain ⟨G,hG,_,_,f,_⟩ := works H hH
  exact ⟨G,hG,fun ⟨x⟩ => ⟨(f x).2⟩⟩

theorem bounded_output (h : CMSOBelow D C)
    (b : ∃ n : ℕ, ∀ G ∈ C, Nat.card G.B ≤ n) :
    ∃ n : ℕ, ∀ G ∈ D, Nat.card G.B ≤ n := by
  obtain ⟨k,c,τ,works⟩ := h
  obtain ⟨n,bound⟩ := b
  refine ⟨c * n,?_⟩
  intro H hH
  obtain ⟨G,hG,_,_,f,inj,_⟩ := works H hH
  apply (Nat.card_le_card_of_injective f inj).trans
  rw [Nat.card_prod,Nat.card_fin]
  exact Nat.mul_le_mul_left c (bound G hG)

/-- A guard that also holds on the empty input. -/
def PlainMSO.allow (k : ℕ) : PlainMSO 0 k := .neg (.ex (.neg (.eq 0 0)))

theorem PlainMSO.allow_holds (G : Graph) (s : Fin k → Set G.B) :
    (PlainMSO.allow k).holds G.asMatrix Fin.elim0 s :=
  fun ⟨_,hne⟩ => hne rfl

theorem universal_below (h : TransducesAll C) (D : Set Graph) : MSOBelow D C := by
  obtain ⟨k,τ,works⟩ := h
  refine ⟨k,1,⟨PlainMSO.allow k,fun _ => τ.domain,fun _ _ => τ.edge⟩,?_⟩
  intro H _
  obtain ⟨G,hG,s,e,edges⟩ := works H
  refine ⟨G,hG,s,PlainMSO.allow_holds G s,fun x => (0,(e x).val),?_,?_,edges⟩
  · intro x y he
    exact e.injective (Subtype.ext (congrArg Prod.snd he))
  · intro i x
    change τ.domain.selects G s x ↔ ∃ z, ((0 : Fin 1),(e z).val) = (i,x)
    constructor
    · intro hx
      let a : (τ.output G s).B := ⟨x,hx⟩
      exact ⟨e.symm a,Prod.ext (Subsingleton.elim _ _) (congrArg Subtype.val
        (e.apply_symm_apply a))⟩
    · rintro ⟨z,hz⟩
      rw [← (Prod.mk.inj hz).2]
      exact (e z).property

/-- For targets of bounded order the only obstacle is an empty source.
Select one vertex, use a copy for each possible target vertex and mark
both the occupied copies and pairs that should be adjacent. An empty
target needs no vertex, even when its source is empty. -/
theorem bounded_below (b : ∃ n : ℕ, ∀ G ∈ D, Nat.card G.B ≤ n)
    (h : ∀ H ∈ D, ∃ G ∈ C, Nonempty H.B → Nonempty G.B) : MSOBelow D C := by
  obtain ⟨n,bound⟩ := b
  obtain ⟨k,⟨idx⟩⟩ := Finite.exists_equiv_fin (Fin n ⊕ (Fin n × Fin n))
  refine ⟨k,n,⟨PlainMSO.allow k,fun i => .mem 0 (idx (.inl i)),
    fun i j => .mem 0 (idx (.inr (i,j)))⟩,?_⟩
  intro H hH
  obtain ⟨G,hG,ne⟩ := h H hH
  obtain ⟨m,⟨e⟩⟩ := Finite.exists_equiv_fin H.B
  have le : m ≤ n := by
    have hm := bound H hH
    rwa [Nat.card_congr e,Nat.card_fin] at hm
  let t := Fin.castLE le ∘ e
  have inj : Function.Injective t := (Fin.castLE_injective le).comp e.injective
  let f : H.B → Fin n × G.B := fun z => (t z,Classical.choice (ne ⟨z⟩))
  let marks : Fin n ⊕ (Fin n × Fin n) → Set G.B
    | .inl i => {x | ∃ z, f z = (i,x)}
    | .inr (i,j) => {_u | ∃ a b, t a = i ∧ t b = j ∧ H.E a b}
  let s := marks ∘ idx.symm
  refine ⟨G,hG,s,PlainMSO.allow_holds G s,f,?_,?_,?_⟩
  · intro x y he
    exact inj (congrArg Prod.fst he)
  · intro i x
    change x ∈ marks (idx.symm (idx (.inl i))) ↔ _
    rw [idx.symm_apply_apply]
    rfl
  · intro x y
    change H.E x y ↔ (f x).2 ∈ marks (idx.symm (idx (.inr (t x,t y))))
    rw [idx.symm_apply_apply]
    change H.E x y ↔ ∃ a b, t a = t x ∧ t b = t y ∧ H.E a b
    refine ⟨fun hxy => ⟨x,y,rfl,rfl,hxy⟩,?_⟩
    rintro ⟨a,b,ha,hb,hab⟩
    rwa [← inj ha,← inj hb]

theorem bounded_target (h : CMSOBelow D C)
    (b : ∃ n : ℕ, ∀ G ∈ D, Nat.card G.B ≤ n) : MSOBelow D C :=
  bounded_below b (source_needed h)

theorem bounded_input (h : CMSOBelow D C)
    (b : ∃ n : ℕ, ∀ G ∈ C, Nat.card G.B ≤ n) : MSOBelow D C :=
  bounded_target h (bounded_output h b)

end Seese
