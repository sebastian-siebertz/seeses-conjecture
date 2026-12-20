module

public import Seese.BigBackward

/-! Lift the transduction on the finite induced subgraphs to the original
    graphs. A first mark chooses the finite subgraph witnessing an output.
    No formula has to recognize whether the marked subgraph is finite. -/

@[expose] public section

namespace Seese
namespace BigLift

open GraphTransduction

variable {k : ℕ}

/-- The transduction taking the induced subgraph on its single mark. -/
def induced : BigTransduction 1 where
  domain := .mem 0 0
  edge := .entry 0 1
  symm G _ _ _ _ _ h := G.symm h
  loopless G _ x _ := G.loopless x

theorem induced_realizes (G : BigGraph) (D : Set G.B) (hd : D.Finite) :
    induced.Realizes G (fun _ => D) (G.restrict D hd).big Subtype.val := by
  refine ⟨Subtype.val_injective,?_,fun _ _ => Iff.rfl⟩
  intro x
  constructor
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact y.property

/-- All the parameters of the finite transduction are lifted to the
    ambient graph together with the extra mark for the induced subgraph. -/
theorem lift_edge (φ : PlainMSO 2 k) (G : BigGraph) (D : Set G.B) (hd : D.Finite)
    (s : Fin k → Set (G.restrict D hd).B) :
    ∃ t, ∀ x y : (G.restrict D hd).B,
      (induced.small.pull φ).joinsBig G t x.val y.val ↔ φ.joins (G.restrict D hd) s x y := by
  let t (i : Fin (1+k)) : Set G.B :=
    if hi : i.val < k then Subtype.val '' s ⟨i.val,hi⟩ else D
  have ht : t ∘ mark k = fun _ : Fin 1 => D := by
    funext j
    simp [t,mark]
  have hs : (fun c : Fin k => (Subtype.val : D → G.B) ⁻¹' t (free 1 c)) = s := by
    funext c
    simp [t, free, c.isLt]
    exact Set.preimage_image_eq _ Subtype.val_injective
  refine ⟨t,?_⟩
  intro x y
  let v : Fin 2 → D := fun i => if i = 0 then x else y
  have hv : Subtype.val ∘ v = fun i => if i = 0 then x.val else y.val := by
    funext i
    by_cases hz : i = 0 <;> simp [v,hz]
  have iff' := (induced_realizes G D hd).pull_iff φ v t ht
  erw [hs,hv] at iff'
  exact iff'.trans (φ.holdsBig_finite (G.restrict D hd) v s)

/-- Symmetrize explicitly. The assertion for the original formula was
    only about finite inputs, while the new formula may run on any graph. -/
def symmetricEdge (φ : PlainMSO 2 k) : PlainMSO 2 (k+1) :=
  .conj (.neg (.eq 0 1)) (.conj
    (φ.reindex id Fin.succ)
    (φ.reindex (fun i => if i = 0 then 1 else 0) Fin.succ))

theorem symmetricEdge_iff (φ : PlainMSO 2 k) (G : BigGraph)
    (s : Fin (k+1) → Set G.B) (x y : G.B) :
    (symmetricEdge φ).joinsBig G s x y ↔
      x ≠ y ∧ φ.joinsBig G (s ∘ Fin.succ) x y ∧ φ.joinsBig G (s ∘ Fin.succ) y x := by
  let v (i : Fin 2) := if i = 0 then x else y
  have rev : v ∘ (fun i : Fin 2 => if i = 0 then 1 else 0) =
      fun i => if i = 0 then y else x := by
    funext i
    by_cases hz : i = 0 <;> simp [v,hz]
  change (symmetricEdge φ).holdsBig G v s ↔ _
  unfold symmetricEdge
  rw [PlainMSO.holdsBig,PlainMSO.holdsBig,PlainMSO.holdsBig,PlainMSO.holdsBig,
    PlainMSO.reindex_holdsBig,PlainMSO.reindex_holdsBig,rev]
  rfl

def lift (φ : PlainMSO 2 k) : BigTransduction (k+1) where
  domain := .mem 0 0
  edge := symmetricEdge φ
  symm := by
    intro G s x y _ _ h
    obtain ⟨hne,hxy,hyx⟩ := (symmetricEdge_iff φ G s x y).mp h
    exact (symmetricEdge_iff φ G s y x).mpr ⟨hne.symm,hyx,hxy⟩
  loopless := by
    intro G s x _ h
    exact ((symmetricEdge_iff φ G s x x).mp h).1 rfl

theorem embedding (φ : PlainMSO 2 k) (G : BigGraph) (H : Graph)
    (t : Fin k → Set G.B) (f : H.B → G.B) (inj : Function.Injective f)
    (edge : ∀ x y, H.E x y ↔ φ.joinsBig G t (f x) (f y)) :
    ∃ u, (lift φ).Produces G u H := by
  let u := prepend (Set.range f) t
  have hu : u ∘ Fin.succ = t := by funext i; simp [u,prepend]
  refine ⟨u,Equiv.ofInjective f inj,?_⟩
  intro x y
  change H.E x y ↔ (symmetricEdge φ).joinsBig G u (f x) (f y)
  rw [symmetricEdge_iff,hu,← edge,← edge]
  exact ⟨fun h => ⟨fun eq => H.loopless x (inj eq ▸ h),h,H.symm h⟩,fun h => h.2.1⟩

end BigLift

theorem big_lift {C : Set BigGraph} (h : TransducesAll (finiteParts C)) :
    ∃ k : ℕ, ∃ τ : BigTransduction k, ∀ H : Graph, ∃ G ∈ C, ∃ s, τ.Produces G s H := by
  obtain ⟨k,τ,all⟩ := h
  refine ⟨_,BigLift.lift (BigLift.induced.small.pull τ.edge),?_⟩
  intro H
  obtain ⟨_,⟨G,hG,D,hd,rfl⟩,s,e,he⟩ := all H
  obtain ⟨t,ht⟩ := BigLift.lift_edge τ.edge G D hd s
  let f (x : H.B) : G.B := (e x).val.val
  have inj : Function.Injective f := by
    intro x y eq
    exact e.injective (Subtype.ext (Subtype.ext eq))
  refine ⟨G,hG,BigLift.embedding _ G H t f inj ?_⟩
  intro x y
  exact (he x y).trans (ht (e x).val (e y).val).symm

end Seese
