module

public import Seese.ForestDefs
public import Seese.Matching
public import Seese.Quantifiers

/-! Section 6.3. Pairing endpoints by marking the positions of list entries.
The formula is independent of the number and lengths of the paths. -/

@[expose] public section

namespace Seese

namespace Literature

/-- Vertex Menger, with the separator allowed to meet either terminal set.
The paths are recorded by their vertex sequences and pairwise disjoint supports. -/
structure Menger : Prop where
  apply {B : Type} [Finite B] (J : B → B → Prop)
      (sym : ∀ x y, J x y → J y x) (irr : ∀ x, ¬ J x x)
      (X Y : Set B) (disj : Disjoint X Y) (h : ℕ) :
      Separated X Y J h ∨
      ∃ (P : Fin h → Set B) (p : Fin h → ℕ → B) (n : Fin h → ℕ),
        (∀ i j x, x ∈ P i → x ∈ P j → i = j) ∧
        (∀ i, p i 0 ∈ X ∧ p i (n i) ∈ Y) ∧
        (∀ i l, l ≤ n i → p i l ∈ P i) ∧
        (∀ i l, l < n i → J (p i l) (p i (l+1)))

end Literature

namespace GraphPaths


variable {L κ : Type} {k : ℕ}

abbrev Marks (L : Type) (k : ℕ) := Option (L ⊕ Fin k)

def pick (f : ListFormulas L κ k) : GraphFormula (Marks L k) :=
  .conj (.mem false none) (.orFin fun i =>
    .conj (.mem false (some (.inr i)))
      ((f.entry i).rename id (fun a => some (.inl a))))

variable {G : Graph} {V : Set G.B} {d : G.B → κ × List G.B} {s : L → Set G.B}

def marks (V : Set G.B) (d : G.B → κ × List G.B) (s : L → Set G.B)
    (R : G.B → G.B → Prop) (k : ℕ) : Marks L k → Set G.B
  | none => V
  | some (.inl a) => s a
  | some (.inr i) => {x | ∃ y, (d x).2[i.val]? = some y ∧ R x y}

theorem pick_iff {f : ListFormulas L κ k} (hf : f.Gives G s V d)
    (R : G.B → G.B → Prop) (x y : G.B) :
    GraphFormula.eval (pick f) G (marks (G := G) V d s R k) x y ↔
      x ∈ V ∧ y ∈ (d x).2 ∧ R x y := by
  unfold GraphFormula.eval pick
  erw [MSO.holds, MSO.orFin_iff]
  change x ∈ V ∧ (∃ i : Fin k, (∃ z, (d x).2[i.val]? = some z ∧ R x z) ∧
    GraphFormula.eval (f.entry i) G s x y) ↔ _
  refine and_congr_right fun hx => ?_
  obtain ⟨le,_,entry⟩ := hf x hx
  simp only [entry]
  constructor
  · rintro ⟨i,⟨z,hz,hR⟩,hy⟩
    obtain rfl := Option.some.inj (hz.symm.trans hy)
    exact ⟨List.mem_of_getElem? hy,hR⟩
  · rintro ⟨hy,hR⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hy
    have e := (List.getElem?_eq_getElem hi).trans (congrArg some he)
    exact ⟨⟨i,lt_of_lt_of_le hi le⟩,⟨y,e,hR⟩,e⟩

def either {T : Type} (p q : GraphFormula T) : GraphFormula T :=
  .neg (.conj (.neg p) (.neg q))

theorem either_iff {T : Type} (p q : GraphFormula T) (G : Graph) (s x y) :
    GraphFormula.eval (either p q) G s x y ↔
      GraphFormula.eval p G s x y ∨ GraphFormula.eval q G s x y := by
  change ¬ (¬ GraphFormula.eval p G s x y ∧ ¬ GraphFormula.eval q G s x y) ↔ _
  tauto

def arc (f g : ListFormulas L κ k) : GraphFormula (Marks L k ⊕ Marks L k) :=
  either ((pick f).rename id Sum.inl) ((pick g).rename id Sum.inr)

def edge (f g : ListFormulas L κ k) : GraphFormula (Marks L k ⊕ Marks L k) :=
  either (arc f g) ((arc f g).rename Bool.not id)

variable {e : G.B → κ × List G.B} {t : L → Set G.B}
    {f g : ListFormulas L κ k}

theorem edge_iff (hf : f.Gives G s V d) (hg : g.Gives G t V e)
    (R : G.B → G.B → Prop) (sym : ∀ x y, R x y → R y x)
    (sub : ∀ x y, R x y → ListGraph V d e x y) :
    ∃ u, ∀ x y, GraphFormula.eval (edge f g) G u x y ↔ R x y := by
  let u := Sum.elim (marks (G := G) V d s R k) (marks (G := G) V e t R k)
  have a (x y : G.B) : GraphFormula.eval (arc f g) G u x y ↔
      ListArc V d e x y ∧ R x y := by
    rw [arc, either_iff]
    change GraphFormula.eval (pick f) G (marks (G := G) V d s R k) x y ∨
      GraphFormula.eval (pick g) G (marks (G := G) V e t R k) x y ↔ _
    rw [pick_iff hf, pick_iff hg]
    unfold ListArc
    tauto
  refine ⟨u,fun x y => ?_⟩
  have b : GraphFormula.eval ((arc f g).rename Bool.not id) G u x y ↔
      GraphFormula.eval (arc f g) G u y x := by
    unfold GraphFormula.eval
    erw [MSO.holds, Function.comp_id]
    have eq : (fun b : Bool => if b then y else x) ∘ Bool.not =
        (fun b : Bool => if b then x else y) := by funext b; cases b <;> rfl
    erw [eq]
    rfl
  rw [edge, either_iff, b, a, a]
  exact ⟨fun h => h.elim And.right (fun h => sym _ _ h.2),
    fun h => (sub x y h).elim (fun ha => .inl ⟨ha,h⟩) (fun ha => .inr ⟨ha,sym _ _ h⟩)⟩


/-- Closure under a binary relation expresses reachability. -/
def reach {T : Type} (p : GraphFormula T) : GraphFormula T :=
  .allSet (.imp (.mem false none) (.imp
    (.all (.all (.imp (.mem (some none) none) (.imp
      (p.rename (fun b => if b then none else some none) some)
      (.mem none none))))) (.mem true none)))

theorem reach_iff {T : Type} (p : GraphFormula T) (G : Graph) (u x y) :
    GraphFormula.eval (reach p) G u x y ↔
      ∀ S : Set G.B, x ∈ S → (∀ a b, a ∈ S → GraphFormula.eval p G u a b → b ∈ S) →
        y ∈ S := by
  unfold GraphFormula.eval reach
  erw [MSO.allSet_holds]
  apply forall_congr'
  intro S
  erw [MSO.imp_holds,MSO.imp_holds,MSO.all_holds]
  refine imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  apply forall_congr'
  intro a
  erw [MSO.all_holds]
  apply forall_congr'
  intro b
  erw [MSO.imp_holds, MSO.imp_holds]
  refine imp_congr Iff.rfl (imp_congr ?_ Iff.rfl)
  have he : bindOne b (bindOne a (fun z : Bool => if z then y else x)) ∘
      (fun z : Bool => if z then none else some none) =
      fun z : Bool => if z then b else a := by funext z; cases z <;> rfl
  change p.holds G.asMatrix _ u ↔ _
  erw [he]

theorem path_or_separator
    (menger : Literature.Menger) (hf : f.Gives G s V d) (hg : g.Gives G t V e)
    {X Y : Set G.B} (hd : GoodLists V X d) (he : GoodLists V Y e)
    (disj : Disjoint X Y) (h : ℕ) :
    Available (reach (edge f g)) G X Y h ∨ Separated X Y (ListGraph V d e) h := by
  let J := ListGraph V d e
  have sym : ∀ x y, J x y → J y x := fun _ _ h => Or.symm h
  have irr : ∀ x, ¬ J x x := by
    obtain ⟨r,hr⟩ := hd.acyclic
    obtain ⟨w,hw⟩ := he.acyclic
    intro x h
    obtain ⟨hx,hx'⟩ := Or.elim h id id
    exact hx'.elim (fun ha => (lt_irrefl _ (hr hx hx ha))) (fun ha => (lt_irrefl _ (hw hx hx ha)))
  rcases menger.apply J sym irr X Y disj h with hsep | ⟨P,p,n,unique,ends,inside,steps⟩
  · exact Or.inr hsep
  left
  let R := fun x y => J x y ∧ ∃ i, x ∈ P i ∧ y ∈ P i
  have hs : ∀ x y, R x y → R y x := by
    rintro x y ⟨a,i,b,c⟩
    exact ⟨sym x y a,i,c,b⟩
  obtain ⟨u,hu⟩ := edge_iff hf hg R hs (fun _ _ h => h.1)
  have start (i) := inside i 0 (Nat.zero_le _)
  have finish (i) := inside i (n i) (le_refl _)
  refine ⟨u,fun i => p i 0,fun i => p i (n i),?_,?_,fun i => (ends i).1,fun i => (ends i).2,?_⟩
  · intro i j e
    exact unique i j _ (start i) (by dsimp only at e; rw [e]; exact start j)
  · intro i j e
    exact unique i j _ (finish i) (by dsimp only at e; rw [e]; exact finish j)
  intro i j
  rw [reach_iff]
  simp only [hu]
  constructor
  · intro h
    have hc : ∀ a b, a ∈ P i → R a b → b ∈ P i := by
      rintro a b ha ⟨_,l,hal,hbl⟩
      exact (unique i l a ha hal).symm ▸ hbl
    exact unique i j _ (h (P i) (start i) hc) (finish j)
  · rintro rfl S h0 hc
    suffices ∀ l, l ≤ n i → p i l ∈ S from this _ (le_refl _)
    intro l hl
    induction l with
    | zero => exact h0
    | succ l ih =>
      have lt : l < n i := hl
      exact hc _ _ (ih lt.le) ⟨steps i l lt,i,inside i l lt.le,inside i (l+1) hl⟩

end GraphPaths
end Seese
