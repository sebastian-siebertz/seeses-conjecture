module

public import Seese.TreeCodingDefs

/-! Reading a label on the path from a leaf toward the root. The path
carries one of k possible states. Its reachability test quantifies k
sets of nodes and checks that they are closed under every transition. -/

@[expose] public section

namespace Seese.TreeCoding

variable {V S : Type} {k : ℕ}

/-- Bind a block of additional unary predicates without changing the
meaning of the names of the free predicates. -/
def allSets {S : Type} : (k : ℕ) → MSO V (Fin k ⊕ S) → MSO V S
  | 0, p => p.rename id (Sum.elim Fin.elim0 id)
  | k+1, p => .allSet (allSets (S := Option S) k (p.rename id
      (Sum.elim (Fin.cases (.inr none) Sum.inl) (fun u => .inr (some u)))))

theorem allSets_iff (k : ℕ) (p : MSO V (Fin k ⊕ S)) (M : RowMatrix) (v s) :
    (allSets k p).holds M v s ↔
      ∀ a : Fin k → Set M.B, p.holds M v (Sum.elim a s) := by
  induction k generalizing S with
  | zero =>
    have e (a : Fin 0 → Set M.B) :
        s ∘ Sum.elim (Fin.elim0 : Fin 0 → S) id = Sum.elim a s := by
      funext i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    simp only [allSets,MSO.holds,Function.comp_id]
    exact ⟨fun h a => e a ▸ h,fun h => (e _).symm ▸ h Fin.elim0⟩
  | succ k ih =>
    simp only [allSets,MSO.allSet_holds,MSO.holds,ih,Function.comp_id]
    constructor
    · intro h a
      refine Eq.mp (congrArg (fun w => p.holds M v w) ?_) (h (a 0) (a ∘ Fin.succ))
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl
    intro h A a
    refine Eq.mp (congrArg (fun w => p.holds M v w) ?_) (h (prepend A a))
    funext i
    cases i with
    | inl i => cases i using Fin.cases <;> rfl
    | inr i => rfl

namespace Tree

/-- At each node the operations have the arities in Section 10.1.
At a join the label passes unchanged to the parent. The table can
be empty, and pairs of the form (i,i) are allowed. -/
def Valid (T : Tree k) : Prop :=
  ∀ x,
    ((¬ ∃ y, T.M.E x y) ∧ (∃! i, x ∈ T.label (initial i)) ∧
       (∀ i j, x ∉ T.label (change i j)) ∧ (∀ i j, x ∉ T.label (join i j))) ∨
    ((∃! y, T.M.E x y) ∧ (∀ i, x ∉ T.label (initial i)) ∧
       (∀ i, ∃! j, x ∈ T.label (change i j)) ∧ (∀ i j, x ∉ T.label (join i j))) ∨
    ((∃ y, T.M.E x y) ∧ (∀ i, x ∉ T.label (initial i)) ∧
       (∀ i j, x ∈ T.label (change i j) ↔ i = j) ∧
       (∀ i j, x ∈ T.label (join i j) → x ∈ T.label (join j i)))

def Leaf (T : Tree k) (x : T.M.B) := ¬ ∃ y, T.M.E x y

def Step (T : Tree k) (p q : T.M.B × Fin k) : Prop :=
  T.M.E q.1 p.1 ∧ q.1 ∈ T.label (change p.2 q.2)

/-- The label of the vertex introduced at x, after evaluating the node y. -/
def Reads (T : Tree k) (x y : T.M.B) (i : Fin k) : Prop :=
  ∃ j, x ∈ T.label (initial j) ∧ Relation.ReflTransGen T.Step (x,j) (y,i)

def Closed (T : Tree k) (A : Fin k → Set T.M.B) : Prop :=
  ∀ i j x y, x ∈ A i → T.M.E y x → y ∈ T.label (change i j) → y ∈ A j

theorem reads_iff (T : Tree k) (x y : T.M.B) (i : Fin k) :
    T.Reads x y i ↔ ∀ A : Fin k → Set T.M.B,
      (∀ j, x ∈ T.label (initial j) → x ∈ A j) → T.Closed A → y ∈ A i := by
  constructor
  · rintro ⟨j,hj,h⟩ A start step
    have follow {p : T.M.B × Fin k}
        (path : Relation.ReflTransGen T.Step (x,j) p) : p.1 ∈ A p.2 := by
      induction path with
      | refl => exact start _ hj
      | tail _ edge ih => exact step _ _ _ _ ih edge.1 edge.2
    exact follow h
  intro test
  refine test (fun l => {u | T.Reads x u l}) (fun l hl => ⟨l,hl,.refl⟩) ?_
  rintro a b u v ⟨j,hj,h⟩ e f
  exact ⟨j,hj,h.tail ⟨e,f⟩⟩

end Tree

def closure (k : ℕ) : MSO V (Fin k ⊕ Bit k) :=
  MSO.andFin fun i => MSO.andFin fun j =>
    .all (.all (.imp (.mem (some none) (.inl i))
      (.imp (.entry none (some none)) (.imp (.mem none (.inr (change i j)))
        (.mem none (.inl j))))))

def reads (x y : V) (i : Fin k) : MSO V (Bit k) :=
  allSets k (.imp
    (MSO.andFin fun j => .imp (.mem x (.inr (initial j))) (.mem x (.inl j)))
    (.imp (closure k) (.mem y (.inl i))))

theorem reads_iff (x y : V) (i : Fin k) (T : Tree k) (v : V → T.M.B) :
    (reads x y i).holds T.M v T.label ↔ T.Reads (v x) (v y) i := by
  rw [Tree.reads_iff]
  simp only [reads,allSets_iff,MSO.imp_holds,MSO.andFin_iff,closure,
    MSO.all_holds,MSO.holds,Tree.Closed]
  rfl

end Seese.TreeCoding
