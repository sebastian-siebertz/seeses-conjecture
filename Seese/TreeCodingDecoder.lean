module

public import Seese.TreeCodingLabels

/-! Evaluation of clique expressions. Joining two leaves requires two
different children of the same node. This selects the lowest common
ancestor and gives the labels on the two incoming branches. -/

@[expose] public section

namespace Seese.TreeCoding

variable {V : Type} {k : ℕ}

def Tree.Adj (T : Tree k) (x y : T.M.B) : Prop :=
  ∃ u a b, T.M.E u a ∧ T.M.E u b ∧ a ≠ b ∧
    ∃ i j, T.Reads x a i ∧ T.Reads y b j ∧ u ∈ T.label (join i j)

/-- Semantic evaluation of an expression, stated independently of the
formulas used by the decoder. -/
def Tree.Explains (T : Tree k) (G : Graph) : Prop :=
  T.Valid ∧ ∃ e : G.B ≃ {x // T.Leaf x},
    ∀ x y, G.E x y ↔ T.Adj (e x).val (e y).val

def joinTest (k : ℕ) (x y : V) : MSO V (Bit k) :=
  let u : Option (Option (Option V)) := some (some none)
  let a : Option (Option (Option V)) := some none
  let b : Option (Option (Option V)) := none
  let labels : MSO (Option (Option (Option V))) (Bit k) :=
    MSO.orFin fun i => MSO.orFin fun j =>
      .conj (reads (some (some (some x))) a i)
        (.conj (reads (some (some (some y))) b j) (.mem u (join i j)))
  .ex (.ex (.ex (.conj (.entry u a) (.conj (.entry u b)
    (.conj (.neg (.eq a b)) labels)))))

theorem joinTest_iff (x y : V) (T : Tree k) (v : V → T.M.B) :
    (joinTest k x y).holds T.M v T.label ↔ T.Adj (v x) (v y) := by
  simp only [joinTest,MSO.holds,MSO.orFin_iff,reads_iff,Tree.Adj]
  rfl

theorem color_index (T : Tree k) : T.colors ∘ index k = T.label := by
  funext a
  simp [Tree.colors]

def leaves (k : ℕ) : PlainMSO 1 (count k) := .neg (.ex (.entry 1 0))

theorem leaves_iff (T : Tree k) (x : T.M.B) :
    (leaves k).holds T.M (fun _ => x) T.colors ↔ T.Leaf x := by
  simp only [leaves,PlainMSO.holds,Tree.Leaf]
  rfl

/-- Symmetrize and remove loops so the formulas also give a simple
graph on trees that are not expressions. -/
noncomputable def links (k : ℕ) : PlainMSO 2 (count k) :=
  let p : MSO (Fin 2) (Bit k) :=
    .conj (.neg (.eq 0 1)) (.conj (joinTest k 0 1) (joinTest k 1 0))
  p.toPlain id (index k)

theorem links_iff (T : Tree k) (x y : T.M.B) :
    (links k).holds T.M (fun i => if i = 0 then x else y) T.colors ↔
      x ≠ y ∧ T.Adj x y ∧ T.Adj y x := by
  simp only [links,MSO.toPlain_holds,color_index,MSO.holds,joinTest_iff]
  rfl

noncomputable def evaluate (k : ℕ) : Decoder k where
  domain := leaves k
  edge := links k
  symm := by
    intro T x y e
    obtain ⟨ne,xy,yx⟩ := (links_iff T x y).mp e
    exact (links_iff T y x).mpr ⟨ne.symm,yx,xy⟩
  loopless := by
    intro T x e
    have h := (links_iff T x x).mp (by simpa using e)
    exact h.1 rfl

/-- Every expression for G evaluates to G, even when its vertices were
named differently from the leaves of the expression. -/
theorem evaluate_correct {G : Graph} {T : Tree k} (h : T.Explains G) :
    G.Isomorphic ((evaluate k).output T) := by
  obtain ⟨_,e,he⟩ := h
  let relabel := Equiv.subtypeEquivRight (fun x => (leaves_iff T x).symm)
  refine ⟨e.trans relabel,?_⟩
  intro x y
  refine Iff.trans ?_ (links_iff T (e x).val (e y).val).symm
  rw [← he,← he]
  exact ⟨fun hxy => ⟨fun eq => G.loopless y (e.injective (Subtype.ext eq) ▸ hxy),
    hxy,G.symm hxy⟩,fun hxy => hxy.2.1⟩

end Seese.TreeCoding
