module

public import Seese.Graph
public import Seese.PlainMSO

/-! No-copy MSO transductions of finite graphs.

A transduction consists of two ordinary finite formulas and a fixed number
of unary parameters. For every choice of those parameters, its output is
a simple graph on a subset of the input vertices. All output graphs are
considered up to isomorphism, including the empty graph.

The syntax `PlainMSO` is shared with matrices. On a graph the unary column
atom means just x = x, since every vertex is a column. -/

@[expose] public section

namespace Seese

theorem col_on_graph {m k : ℕ} (i : Fin m) (G : Graph) (v : Fin m → G.B)
    (s : Fin k → Set G.B) :
    (PlainMSO.col i).holds G.asMatrix v s ↔ (PlainMSO.eq i i).holds G.asMatrix v s :=
  ⟨fun _ => rfl,fun _ => Set.mem_univ _⟩

def Graph.Isomorphic (H G : Graph) : Prop :=
  ∃ e : H.B ≃ G.B, ∀ x y, H.E x y ↔ G.E (e x) (e y)

variable {k : ℕ}

def PlainMSO.selects (δ : PlainMSO 1 k) (G : Graph) (s : Fin k → Set G.B)
    (x : G.B) : Prop := δ.holds G.asMatrix (fun _ => x) s

def PlainMSO.joins (ε : PlainMSO 2 k) (G : Graph) (s : Fin k → Set G.B)
    (x y : G.B) : Prop := ε.holds G.asMatrix (fun i => if i = 0 then x else y) s

structure GraphTransduction (k : ℕ) where
  domain : PlainMSO 1 k
  edge : PlainMSO 2 k
  symm : ∀ G s x y, domain.selects G s x → domain.selects G s y →
    edge.joins G s x y → edge.joins G s y x
  loopless : ∀ G s x, domain.selects G s x → ¬ edge.joins G s x x

/-- All assignments are allowed. There is no validity test on the marks. -/
def GraphTransduction.output (τ : GraphTransduction k) (G : Graph)
    (s : Fin k → Set G.B) : Graph where
  B := {x : G.B // τ.domain.selects G s x}
  finiteVertices := inferInstance
  E := fun x y => τ.edge.joins G s x.val y.val
  symm := fun {x y} => τ.symm G s _ _ x.property y.property
  loopless := fun x => τ.loopless G s _ x.property

def GraphTransduction.image (τ : GraphTransduction k) (C : Set Graph) : Set Graph :=
  {H | ∃ G ∈ C, ∃ s, H.Isomorphic (τ.output G s)}

def TransducesAll (C : Set Graph) : Prop :=
  ∃ (k : ℕ) (τ : GraphTransduction k), ∀ H : Graph, H ∈ τ.image C

namespace GraphFormula

variable {L : Type}

/-- Use a new mark for the output domain. Test both directions of the
original formula and exclude loops to ensure every output is simple. -/
def symmetricEdge (φ : GraphFormula L) (e : L ≃ Fin k) : PlainMSO 2 (k+1) :=
  .conj (.neg (.eq 0 1)) (.conj
    (φ.toPlain (fun b => if b then 1 else 0) (Fin.succ ∘ e))
    (φ.toPlain (fun b => if b then 0 else 1) (Fin.succ ∘ e)))

theorem symmetricEdge_iff (φ : GraphFormula L) (e : L ≃ Fin k) (G : Graph)
    (s : Fin (k+1) → Set G.B) (x y : G.B) :
    (symmetricEdge φ e).joins G s x y ↔
      x ≠ y ∧ eval φ G (s ∘ Fin.succ ∘ e) x y ∧ eval φ G (s ∘ Fin.succ ∘ e) y x := by
  let v : Fin 2 → G.asMatrix.B := fun i => if i = 0 then x else y
  have dir : v ∘ (fun b : Bool => if b then 1 else 0) =
      fun b : Bool => if b then y else x := by funext b; cases b <;> rfl
  have rev : v ∘ (fun b : Bool => if b then 0 else 1) =
      fun b : Bool => if b then x else y := by funext b; cases b <;> rfl
  let s' : Fin (k+1) → Set G.asMatrix.B := s
  change (symmetricEdge φ e).holds G.asMatrix v s' ↔ _
  unfold symmetricEdge
  rw [PlainMSO.holds,PlainMSO.holds,PlainMSO.holds,PlainMSO.holds,
    MSO.toPlain_holds,MSO.toPlain_holds,dir,rev]
  rfl

def transduction (φ : GraphFormula L) (e : L ≃ Fin k) : GraphTransduction (k+1) where
  domain := .mem 0 0
  edge := symmetricEdge φ e
  symm := by
    intro G s x y _ _ h
    obtain ⟨hne,hxy,hyx⟩ := (symmetricEdge_iff φ e G s x y).mp h
    exact (symmetricEdge_iff φ e G s y x).mpr ⟨hne.symm,hyx,hxy⟩
  loopless := by
    intro G s x _ h
    exact ((symmetricEdge_iff φ e G s x x).mp h).1 rfl

/-- Promote an embedding of the desired vertices into the input to an
isomorphism onto the entire output by marking exactly its image. -/
theorem realizes (φ : GraphFormula L) (e : L ≃ Fin k) (H G : Graph)
    (s : L → Set G.B) (f : H.B → G.B) (hf : Function.Injective f)
    (he : ∀ i j, H.E i j ↔ eval φ G s (f i) (f j)) :
    ∃ t, H.Isomorphic ((transduction φ e).output G t) := by
  let t := prepend (Set.range f) (s ∘ e.symm)
  have ht : t ∘ Fin.succ ∘ e = s := by
    funext a
    simp [t,prepend]
  refine ⟨t,Equiv.ofInjective f hf,?_⟩
  intro i j
  change H.E i j ↔ (symmetricEdge φ e).joins G t (f i) (f j)
  rw [symmetricEdge_iff,ht,← he,← he]
  exact ⟨fun h => ⟨fun eq => H.loopless i (hf eq ▸ h),h,H.symm h⟩,fun h => h.2.1⟩

end GraphFormula

/-- The selected domain may be empty. Neither the finite enumeration nor
the choice of an isomorphism requires an inhabitant of the target. -/
theorem GraphUniversal.toTransduction {C : Set Graph} (h : GraphUniversal C) :
    TransducesAll C := by
  obtain ⟨L,hL,φ,universal⟩ := h
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨k+1,φ.transduction e,?_⟩
  intro H
  obtain ⟨n,⟨a⟩⟩ := Finite.exists_equiv_fin H.B
  obtain ⟨G,hG,s,f,hf,he⟩ := universal n
    (fun i j => H.E (a.symm i) (a.symm j)) (fun _ => H.loopless _) (fun _ _ => H.symm)
  refine ⟨G,hG,φ.realizes e H G s (f ∘ a) (hf.comp a.injective) ?_⟩
  intro x y
  simpa only [Equiv.symm_apply_apply,Function.comp_apply] using he (a x) (a y)

theorem TransducesAll.universal {C : Set Graph} (h : TransducesAll C) :
    GraphUniversal C := by
  obtain ⟨k,τ,all⟩ := h
  let ψ := τ.edge.named (fun j => decide (j ≠ 0)) id
  refine ⟨Fin k,inferInstance,ψ,?_⟩
  intro n E irrefl sym
  let H : Graph := ⟨Fin n,inferInstance,E,fun {i j} => sym i j,irrefl⟩
  obtain ⟨G,hG,s,e,he⟩ := all H
  let f : Fin n → G.B := fun i => (e i).val
  refine ⟨G,hG,s,f,?_,?_⟩
  · intro i j eq
    exact e.injective (Subtype.ext eq)
  intro i j
  let v : Bool → G.asMatrix.B := fun b => if b then f j else f i
  have slots : v ∘ (fun j : Fin 2 => decide (j ≠ 0)) =
      fun l => if l = 0 then f i else f j := by
    funext l
    by_cases h : l = 0 <;> simp [h,v] <;> rfl
  refine (he i j).trans ?_
  change τ.edge.joins G s (f i) (f j) ↔ ψ.holds G.asMatrix v s
  refine Iff.trans ?_ (τ.edge.named_holds _ _ G.asMatrix v s).symm
  rw [slots]
  rfl

theorem graphUniversal_iff_transducesAll {C : Set Graph} :
    GraphUniversal C ↔ TransducesAll C :=
  ⟨GraphUniversal.toTransduction,TransducesAll.universal⟩

end Seese
