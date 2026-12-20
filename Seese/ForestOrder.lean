module

public import Seese.ForestDFS

/-! Preorder traversal with a supplied order on each set of siblings.
    Roots count as siblings, so no extra element is needed for a new root. -/

@[expose] public section

namespace Seese

variable {B : Type} {S D : Set B} {A L : B → B → Prop}

theorem StrictOn.subset {T : Set B} (h : StrictOn S L) (sub : T ⊆ S) : StrictOn T L :=
  ⟨fun _ a => h.irrefl (sub a), fun _ _ _ a b c => h.trans (sub a) (sub b) (sub c),
    fun _ _ a b => h.total (sub a) (sub b)⟩

theorem StrictOn.asymm (h : StrictOn S L) {x y : B} (hx : x ∈ S) (hy : y ∈ S)
    (lt : L x y) : ¬ L y x :=
  fun back => h.irrefl hx (h.trans hx hy hx lt back)

theorem StrictOn.minimum [Finite B] (h : StrictOn S L) (hs : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ L y x := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hs).elim
  | @insert a S ha _ ih =>
    by_cases non : S.Nonempty
    · obtain ⟨b, hb, least⟩ := ih (h.subset (Set.subset_insert _ _)) non
      have ha' := Set.mem_insert a S
      have hb' := Set.mem_insert_of_mem a hb
      by_cases lt : L a b
      · refine ⟨a, ha', ?_⟩
        rintro y (rfl | hy) ya
        · exact h.irrefl ha' ya
        exact least y hy (h.trans (Set.mem_insert_of_mem a hy) ha' hb' ya lt)
      refine ⟨b, hb', ?_⟩
      rintro y (rfl | hy)
      · exact lt
      exact least _ hy
    refine ⟨a, Set.mem_insert _ _, ?_⟩
    rintro y (rfl | hy)
    · exact h.irrefl (Set.mem_insert _ _)
    exact (non ⟨y, hy⟩).elim

namespace Forest

def Proper (A : B → B → Prop) (x y : B) : Prop := A x y ∧ x ≠ y

def Siblings (A : B → B → Prop) (x y : B) : Prop :=
  ∀ a, Proper A a x ↔ Proper A a y

theorem Siblings.refl (A : B → B → Prop) (x : B) : Siblings A x x := fun _ => Iff.rfl

theorem Siblings.symm {x y : B} (h : Siblings A x y) : Siblings A y x :=
  fun a => (h a).symm

theorem Siblings.trans {x y z : B} (h : Siblings A x y) (g : Siblings A y z) :
    Siblings A x z := fun a => (h a).trans (g a)

theorem Siblings.incomp {x y : B} (h : Siblings A x y) (ne : x ≠ y) : ¬ A x y :=
  fun a => ((h x).mpr ⟨a, ne⟩).2 rfl

theorem Siblings.separate {x y z : B} (h : Siblings A x y) (tr : Tree D A)
    (ax : A x z) (ay : A y z) : x = y := by
  by_contra ne
  exact (tr.chain ax ay).elim (h.incomp ne) (h.symm.incomp (Ne.symm ne))

theorem Tree.after (tr : Tree D A) {x y z : B} (a : Proper A x y) (b : A y z) :
    Proper A x z := ⟨tr.trans a.1 b, by
      rintro rfl
      exact a.2 (tr.antisymm a.1 b)⟩

theorem Tree.before (tr : Tree D A) {x y z : B} (a : A x y) (b : Proper A y z) :
    Proper A x z := ⟨tr.trans a b.1, by
      rintro rfl
      exact b.2 (tr.antisymm b.1 a)⟩

theorem Tree.line (tr : Tree D A) {X : Set B} {z : B} (h : ∀ x ∈ X, A x z) :
    StrictOn X (Proper A) := by
  refine ⟨fun _ _ l => l.2 rfl, fun _ _ _ _ _ _ l m => tr.after l m.1, ?_⟩
  intro x y hx hy ne
  exact (tr.chain (h _ hx) (h _ hy)).imp (fun a => ⟨a, ne⟩) (fun a => ⟨a, ne.symm⟩)

/-- The first ancestor of x that is not an ancestor of y. -/
private theorem Tree.first [Finite B] (tr : Tree D A) {x y : B} (h : ¬ A x y) :
    ∃ a, A a x ∧ ¬ A a y ∧ ∀ z, Proper A z a ↔ A z x ∧ A z y := by
  let X := {z | A z x ∧ ¬ A z y}
  have line : StrictOn X (Proper A) := tr.line (z := x) (fun _ hz => hz.1)
  obtain ⟨a, ⟨ax, nay⟩, least⟩ := line.minimum ⟨x, tr.refl _, h⟩
  refine ⟨a, ax, nay, ?_⟩
  intro z
  constructor
  · intro l
    have zx := tr.trans l.1 ax
    exact ⟨zx, by_contra (fun nzy => least z ⟨zx, nzy⟩ l)⟩
  rintro ⟨zx, zy⟩
  have naz : ¬ A a z := fun az => nay (tr.trans az zy)
  exact ⟨(tr.chain zx ax).resolve_right naz, by rintro rfl; exact nay zy⟩

def Traverse (A L : B → B → Prop) (x y : B) : Prop :=
  Proper A x y ∨ ∃ a b, A a x ∧ A b y ∧ Siblings A a b ∧ L a b

def OrderedChildren (D : Set B) (A L : B → B → Prop) : Prop :=
  ∀ a ∈ D, StrictOn {b ∈ D | Siblings A a b} L

theorem traverse_order [Finite B] (tr : Tree D A) (ord : OrderedChildren D A L) :
    StrictOn D (Traverse A L) := by
  constructor
  · rintro x dx (l | ⟨a, b, ax, bx, ab, lt⟩)
    · exact l.2 rfl
    have da := tr.left ax dx
    obtain rfl := ab.separate tr ax bx
    exact (ord a da).irrefl ⟨da, ab⟩ lt
  · rintro x y z dx dy dz (xy | ⟨a, b, ax, by', ab, lab⟩)
        (yz | ⟨c, d, cy, dz', cd, lcd⟩)
    · exact .inl (tr.after xy yz.1)
    · by_cases cx : A c x
      · exact .inr ⟨c, d, cx, dz', cd, lcd⟩
      have xc : Proper A x c := ⟨(tr.chain xy.1 cy).resolve_right cx,
        fun e => cx (e ▸ tr.refl _)⟩
      exact .inl (tr.after ((cd x).mp xc) dz')
    · exact .inr ⟨a, b, ax, tr.trans by' yz.1, ab, lab⟩
    by_cases e : b = c
    · subst c
      have da := tr.left ax dx
      have ad := ab.trans cd
      exact .inr ⟨a, d, ax, dz', ad, (ord a da).trans ⟨da, Siblings.refl _ _⟩
        ⟨tr.left by' dy, ab⟩ ⟨tr.left dz' dz, ad⟩ lab lcd⟩
    rcases tr.chain by' cy with bc | cb
    · exact .inr ⟨a, b, ax, tr.trans ((cd b).mp ⟨bc, e⟩).1 dz', ab, lab⟩
    exact .inr ⟨c, d, tr.trans ((ab c).mpr ⟨cb, Ne.symm e⟩).1 ax, dz', cd, lcd⟩
  · intro x y dx dy ne
    by_cases xy : A x y
    · exact .inl (.inl ⟨xy, ne⟩)
    by_cases yx : A y x
    · exact .inr (.inl ⟨yx, ne.symm⟩)
    obtain ⟨a, ax, nay, pa⟩ := tr.first xy
    obtain ⟨b, by', _, pb⟩ := tr.first yx
    have ab : Siblings A a b := fun z => (pa z).trans (and_comm.trans (pb z).symm)
    have da := tr.left ax dx
    rcases (ord a da).total ⟨da, Siblings.refl _ _⟩ ⟨tr.left by' dy, ab⟩
        (fun e => nay (e.symm ▸ by')) with l | l
    · exact .inl (.inr ⟨a, b, ax, by', ab, l⟩)
    exact .inr (.inr ⟨b, a, by', ax, ab.symm, l⟩)

end Forest
end Seese
