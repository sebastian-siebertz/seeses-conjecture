module

public import Seese.RankDefs
public import Seese.ForestLists
public import Seese.GraphPaths

/-! Section 6. Extend the order on V to X, V, Y in this order.
    Within each terminal set compare the traces on V lexicographically. -/

@[expose] public section

namespace Seese
namespace ExtendOrder

variable {B L : Type}

/-- The first coordinate where the two rows differ has a zero in row x. -/
def Lex (E : B → B → Prop) (V : Set B) (R : B → B → Prop) (x y : B) : Prop :=
  ∃ v ∈ V, ¬ E x v ∧ E y v ∧ ∀ w ∈ V, R w v → (E x w ↔ E y w)

theorem lex_order [Finite B] {E R : B → B → Prop} {V X : Set B} (h : StrictOn V R)
    (diff : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ v ∈ V, ¬ (E x v ↔ E y v)) :
    StrictOn X (Lex E V R) := by
  constructor
  · rintro x _ ⟨_,_,no,yes,_⟩
    exact no yes
  · rintro x y z _ _ _ ⟨u,hu,xu,yu,xy⟩ ⟨v,hv,yv,zv,yz⟩
    have ne : u ≠ v := fun e => yv (e ▸ yu)
    rcases h.total hu hv ne with uv | vu
    · refine ⟨u,hu,xu,(yz u hu uv).mp yu,?_⟩
      intro w hw wu
      exact (xy w hw wu).trans (yz w hw (h.trans hw hu hv wu uv))
    · refine ⟨v,hv,fun xv => yv ((xy v hv vu).mp xv),zv,?_⟩
      intro w hw wv
      exact (xy w hw (h.trans hw hv hu wv vu)).trans (yz w hw wv)
  · intro x y hx hy ne
    let D := {v ∈ V | ¬ (E x v ↔ E y v)}
    obtain ⟨v,hv,least⟩ := (h.subset (show D ⊆ V from fun _ hd => hd.1)).minimum
      (diff x hx y hy ne)
    have agree (w) (hw : w ∈ V) (lt : R w v) : E x w ↔ E y w :=
      Classical.byContradiction fun disagree => least w ⟨hw,disagree⟩ lt
    by_cases xv : E x v
    · exact .inr ⟨v,hv.1,fun yv => hv.2 (iff_of_true xv yv),xv,
        fun w hw lt => (agree w hw lt).symm⟩
    exact .inl ⟨v,hv.1,xv,Classical.byContradiction (fun yv => hv.2 (iff_of_false xv yv)),agree⟩

/-- Here the inner bound variable w is compared to the outer variable v
    by the supplied formula for the order. -/
def lexFormula (m : L) (φ : GraphFormula L) : GraphFormula L :=
  .ex (.conj (.mem none m)
    (.conj (.neg (.entry (some false) none))
      (.conj (.entry (some true) none)
        (.all (.imp (.mem none m)
          (.imp (φ.rename (fun b => if b then some none else none) id)
            (.conj
              (.imp (.entry (some (some false)) none) (.entry (some (some true)) none))
              (.imp (.entry (some (some true)) none) (.entry (some (some false)) none)))))))))

theorem lex_iff (m : L) (φ : GraphFormula L) (G : Graph) (s : L → Set G.B) (x y : G.B) :
    GraphFormula.eval (lexFormula m φ) G s x y ↔
      Lex G.E (s m) (GraphFormula.eval φ G s) x y := by
  unfold GraphFormula.eval lexFormula Lex
  erw [MSO.holds]
  apply exists_congr
  intro v
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  erw [MSO.all_holds]
  apply forall_congr'
  intro w
  erw [MSO.imp_holds,MSO.imp_holds]
  refine imp_congr Iff.rfl (imp_congr ?_ ?_)
  · have eq : bindOne w (bindOne v (fun z : Bool => if z then y else x)) ∘
        (fun z : Bool => if z then some none else none) =
        fun z : Bool => if z then v else w := by funext z; cases z <;> rfl
    erw [MSO.holds,eq]
    rfl
  · erw [MSO.holds,MSO.imp_holds,MSO.imp_holds]
    exact iff_iff_implies_and_implies.symm

def appendFormula (m : L) (p q : GraphFormula L) : GraphFormula L :=
  GraphPaths.either (.conj (.mem false m) (.imp (.mem true m) p))
    (.conj (.neg (.mem false m)) (.conj (.neg (.mem true m)) q))

theorem append_iff (m : L) (p q : GraphFormula L) (G : Graph) (s : L → Set G.B) (x y : G.B) :
    GraphFormula.eval (appendFormula m p q) G s x y ↔
      AppendLt (s m) (GraphFormula.eval p G s) (GraphFormula.eval q G s) x y := by
  rw [appendFormula,GraphPaths.either_iff,AppendLt]
  refine or_congr (and_congr Iff.rfl ?_) Iff.rfl
  unfold GraphFormula.eval
  erw [MSO.imp_holds]
  exact imp_iff_not_or

end ExtendOrder

open ExtendOrder in
theorem extend_order {L : Type} [Finite L] (φ : GraphFormula L) :
    ∃ T : Type, ∃ _ : Finite T, ∃ ψ : GraphFormula T,
      ∀ (G : Graph) (X Y V : Set G.B) (s : L → Set G.B), G.Bridge X Y V →
        StrictOn V (GraphFormula.eval φ G s) →
        ∃ t, StrictOn (X ∪ V ∪ Y) (GraphFormula.eval ψ G t) := by
  let T := Option (Option (Option L))
  let p : GraphFormula T := φ.rename id (fun i => some (some (some i)))
  let q := lexFormula (some none) p
  refine ⟨T, inferInstance, appendFormula (some (some none)) (appendFormula none q p) q,?_⟩
  intro G X Y V s bridge ord
  let t : T → Set G.B := bindOne X (bindOne V (bindOne (X ∪ V) s))
  have pOrd : StrictOn V (GraphFormula.eval p G t) := ord
  have qOrder (Z : Set G.B)
      (hd : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∃ v ∈ V, ¬ (G.E x v ↔ G.E y v)) :
      StrictOn Z (GraphFormula.eval q G t) :=
    (lex_order pOrd hd).congr (fun x _ y _ => lex_iff (some none) p G t x y)
  have first : StrictOn (X ∪ V) (GraphFormula.eval (appendFormula none q p) G t) :=
    (append_order (qOrder X bridge.distinctX) pOrd bridge.disjXV.symm).congr
      (fun x _ y _ => append_iff none q p G t x y)
  have dj := Set.disjoint_union_right.mpr ⟨bridge.disjXY.symm,bridge.disjYV⟩
  exact ⟨t,(append_order first (qOrder Y bridge.distinctY) dj).congr
    (fun x _ y _ => append_iff (some (some none)) (appendFormula none q p) q G t x y)⟩

end Seese
