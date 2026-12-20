module

public import Seese.Pullback
public import Seese.ForestDefs

/-! Section 6.3. Apply a single matrix scheme at either end of a bridge. -/

@[expose] public section

namespace Seese.PlainScheme

variable {n c k : ℕ}

open PlainMSO

/-- The extra color is used only outside the column set. -/
def lists (σ : PlainScheme n c k) : ListFormulas (Tags n) (Option (Fin c)) k where
  color
    | none => .neg (.eq false false)
    | some i => (σ.color i).pull (fun _ => false) (fun i => some (some i)) none (some none)
  entry i := (σ.entry i).graphPair

variable {G : Graph} {X V : Set G.B}

def column (x : G.B) (hx : x ∈ V) : (G.matrix X V).V :=
  ⟨⟨x,Or.inr hx⟩,hx⟩

noncomputable def liftList (d : (G.matrix X V).V → Fin c × List (G.matrix X V).B)
    (x : G.B) : Option (Fin c) × List G.B := by
  classical
  exact if h : x ∈ V then
    (some (d (column x h)).1, (d (column x h)).2.map (fun z : (G.matrix X V).B => z.val)) else (none,[])

theorem liftList_eq (d : (G.matrix X V).V → Fin c × List (G.matrix X V).B)
    (x : G.B) (hx : x ∈ V) :
    liftList d x = (some (d (column x hx)).1, (d (column x hx)).2.map (fun z : (G.matrix X V).B => z.val)) := by
  simp [liftList,hx]

theorem realizes_lists {σ : PlainScheme n c k} {s : Fin n → Set (G.matrix X V).B}
    {d : (G.matrix X V).V → Fin c × List (G.matrix X V).B}
    (h : σ.Realizes (G.matrix X V) s d) :
    σ.lists.Gives G (graphMarks G X V s) V (liftList d) := by
  intro x hx
  let a := column (G := G) (X := X) x hx
  obtain ⟨len,colors,entries⟩ := h a
  rw [liftList_eq d x hx]
  refine ⟨by simpa only [List.length_map] using len, ?_, ?_⟩
  · intro j
    cases j with
    | none => exact ⟨fun h => (h rfl).elim, fun h => by contradiction⟩
    | some i =>
      have e := (σ.color i).pull_iff (fun _ => false) (fun j => some (some j))
        none (some none) G X V (fun _ => x) (graphMarks G X V s) (fun _ => a.val) s
        rfl rfl (fun _ => rfl)
        (fun _ z => ⟨fun ⟨u,h,he⟩ => Subtype.ext he ▸ h, fun h => ⟨z,h,rfl⟩⟩)
      have hxv : (fun b : Bool => if b then x else x) = (fun _ => x) := by funext b; cases b <;> rfl
      unfold GraphFormula.eval
      erw [hxv]
      exact e.trans ((colors i).trans ⟨congrArg some, Option.some.inj⟩)
  · intro i y
    change GraphFormula.eval (σ.entry i).graphPair G _ x y ↔
      ((d a).2.map (fun z : (G.matrix X V).B => z.val))[i.val]? = some y
    rw [List.getElem?_map]
    constructor
    · intro hy
      have hd : y ∈ X ∪ V := hy.2.1
      let z : (G.matrix X V).B := ⟨y,hd⟩
      have hz := (entries i z).mp ((graphPair_eval (σ.entry i) G X V s a.val z).mp hy)
      rw [hz]
      rfl
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hy
      exact (graphPair_eval _ _ _ _ _ a.val z).mpr ((entries i z).mpr hz)


theorem Works.graphLists {σ : PlainScheme n c k} (h : σ.Works (G.matrix X V)) :
    ∃ s d, σ.lists.Gives G s V d ∧ GoodLists V X d := by
  classical
  obtain ⟨s,d,r,hd,inj,_,hr⟩ := h
  refine ⟨_,_,realizes_lists hd,?_,?_,?_⟩
  · intro x hx y hy he
    rw [liftList_eq d x hx, liftList_eq d y hy] at he
    have H := Prod.mk.inj he
    have e := inj (show d (column x hx) = d (column y hy) from
      Prod.ext (Option.some.inj H.1) (List.map_injective_iff.mpr Subtype.val_injective H.2))
    exact congrArg (fun z : (G.matrix X V).V => z.val.val) e
  · intro x hx y hy
    rw [liftList_eq d x hx] at hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    exact Or.symm z.property
  · refine ⟨fun x => if h : x ∈ X ∪ V then r ⟨x,h⟩ else 0,?_⟩
    intro x y hx hy he
    rw [liftList_eq d x hx] at he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    dsimp only
    erw [dite_eq_left z.property, dite_eq_left (show x ∈ X ∪ V from Or.inr hx)]
    exact hr _ _ hz

end Seese.PlainScheme
