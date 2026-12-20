module

public import Seese.ForestOrder
public import Mathlib.Data.Set.Card

/-! The parity test used on the ordered induced graph. Mark the last point
and alternate backwards. The first point is unmarked exactly for even size. -/

@[expose] public section

namespace Seese.OrderedParity

variable {B : Type} [Finite B] {S A : Set B} {R : B → B → Prop}

def tail (R : B → B → Prop) (S : Set B) (x : B) : Set B := {y | y ∈ S ∧ R x y}

def FirstMarked (R : B → B → Prop) (S A : Set B) : Prop :=
  ∃ x ∈ S, x ∈ A ∧ ∀ y ∈ S, ¬ R y x

def Alternates (R : B → B → Prop) (S A : Set B) : Prop :=
  ∀ x ∈ S, x ∈ A ↔ ¬ FirstMarked R (tail R S x) A

omit [Finite B] in
theorem suffix (h : StrictOn S R) {x y : B} (hx : x ∈ S) (hy : y ∈ tail R S x) :
    tail R (tail R S x) y = tail R S y := by
  ext z
  exact ⟨fun hz => ⟨hz.1.1,hz.2⟩,
    fun hz => ⟨⟨hz.1,h.trans hx hy.1 hz.1 hy.2 hz.2⟩,hz.2⟩⟩

theorem first_iff (h : StrictOn S R) (a : ∀ x ∈ S, x ∈ A ↔ (tail R S x).ncard % 2 = 0) :
    FirstMarked R S A ↔ S.ncard % 2 = 1 := by
  rcases S.eq_empty_or_nonempty with hem | hn
  · simp [hem,FirstMarked]
  obtain ⟨x,hx,least⟩ := h.minimum hn
  have card : (tail R S x).ncard + 1 = S.ncard := by
    have e : tail R S x = S \ {x} := by
      ext y
      exact ⟨fun hy => ⟨hy.1,fun e => h.irrefl hx ((show y = x from e) ▸ hy.2)⟩,
        fun hy => ⟨hy.1,(h.total hx hy.1 (Ne.symm (show y ≠ x from hy.2))).resolve_right
          (least y hy.1)⟩⟩
    rw [e,Set.ncard_sdiff_singleton_add_one hx]
  have first : FirstMarked R S A ↔ x ∈ A := by
    refine ⟨?_,fun ha => ⟨x,hx,ha,least⟩⟩
    rintro ⟨y,hy,ha,least'⟩
    by_cases e : x = y
    · exact e.symm ▸ ha
    exact ((h.total hx hy e).elim (least' x hx) (least y hy)).elim
  rw [first,a x hx]
  omega

theorem alternating_iff (h : StrictOn S R) :
    Alternates R S A ↔ ∀ x ∈ S, x ∈ A ↔ (tail R S x).ncard % 2 = 0 := by
  constructor
  · intro alt
    suffices ∀ n : ℕ, ∀ x ∈ S, (tail R S x).ncard = n →
        (x ∈ A ↔ (tail R S x).ncard % 2 = 0) from fun x hx => this _ x hx rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hn
      have sub : tail R S x ⊆ S := fun _ h => h.1
      have hh : ∀ y ∈ tail R S x, y ∈ A ↔ (tail R (tail R S x) y).ncard % 2 = 0 := by
        intro y hy
        rw [suffix h hx hy]
        apply ih _ _ y hy.1 rfl
        rw [← hn]
        refine Set.ncard_lt_ncard ?_
        rw [← suffix h hx hy]
        exact ⟨fun _ a => a.1, fun f => h.irrefl hy.1 (f hy).2⟩
      rw [alt x hx,first_iff (h.subset sub) hh]
      omega
  · intro a x hx
    have sub : tail R S x ⊆ S := fun _ h => h.1
    have hh : ∀ y ∈ tail R S x, y ∈ A ↔ (tail R (tail R S x) y).ncard % 2 = 0 := by
      intro y hy
      rw [suffix h hx hy,a y hy.1]
    rw [a x hx,first_iff (h.subset sub) hh]
    omega

theorem even_iff (h : StrictOn S R) :
    (∃ A, Alternates R S A ∧ ¬ FirstMarked R S A) ↔ S.ncard % 2 = 0 := by
  constructor
  · rintro ⟨A,a,b⟩
    rw [first_iff h ((alternating_iff h).mp a)] at b
    omega
  · intro he
    let A := {x | (tail R S x).ncard % 2 = 0}
    refine ⟨A,(alternating_iff h).mpr (fun _ _ => Iff.rfl),?_⟩
    rw [first_iff h (fun _ _ => Iff.rfl)]
    omega


variable {L U T : Type}

/-- Rename the two arguments of an order formula. -/
def less (p : GraphFormula L) (g : L → T) (x y : U) : MSO U T :=
  p.rename (fun b => if b then y else x) g

theorem less_iff (p : GraphFormula L) (g : L → T) (x y : U)
    (G : Graph) (v : U → G.B) (s : T → Set G.B) :
    (less p g x y).holds G.asMatrix v s ↔ GraphFormula.eval p G (s ∘ g) (v x) (v y) := by
  have he : v ∘ (fun b : Bool => if b then y else x) =
      fun b : Bool => if b then v y else v x := by funext b; cases b <;> rfl
  change p.holds G.asMatrix (v ∘ (fun b : Bool => if b then y else x)) (s ∘ g) ↔ _
  erw [he]
  rfl

def first (p : GraphFormula L) (g : L → T) (a : T) (P : MSO (Option U) T) : MSO U T :=
  .ex (.conj P (.conj (.mem none a) (.all (.imp
    (P.rename (Option.map some) id)
    (.neg (less p g none (some none)))))))

theorem first_iff_eval (p : GraphFormula L) (g : L → T) (a : T) (P : MSO (Option U) T)
    (G : Graph) (v : U → G.B) (s : T → Set G.B) (S : Set G.B)
    (e : ∀ x, P.holds G.asMatrix (bindOne x v) s ↔ x ∈ S) :
    (first p g a P).holds G.asMatrix v s ↔
      FirstMarked (GraphFormula.eval p G (s ∘ g)) S (s a) := by
  unfold first FirstMarked
  erw [MSO.holds]
  apply exists_congr
  intro x
  erw [MSO.holds]
  refine and_congr (e x) ?_
  erw [MSO.holds,MSO.all_holds]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro y
  have he : bindOne y (bindOne x v) ∘ Option.map some = bindOne y v := by
    funext j; cases j <;> rfl
  erw [MSO.imp_holds]
  refine imp_congr ?_ ?_
  · erw [MSO.holds,Function.comp_id,he]; exact e y
  · erw [MSO.holds,less_iff]; exact Iff.rfl

def inSet (D U' : T) (x : U) : MSO U T := .conj (.mem x D) (.mem x U')

def alternate (p : GraphFormula L) (g : L → T) (D U' a : T) : MSO U T :=
  let q : MSO (Option U) T := first p g a
    (.conj (inSet D U' none) (less p g (some none) none))
  .all (.imp (inSet D U' none) (.conj (.imp (.mem none a) (.neg q))
    (.imp (.neg q) (.mem none a))))


theorem alternate_eval (p : GraphFormula L) (g : L → T) (D U' a : T)
    (G : Graph) (v : U → G.B) (s : T → Set G.B) :
    (alternate p g D U' a).holds G.asMatrix v s ↔
      Alternates (GraphFormula.eval p G (s ∘ g)) (s D ∩ s U') (s a) := by
  unfold alternate Alternates
  dsimp only
  erw [MSO.all_holds]
  apply forall_congr'
  intro x
  erw [MSO.imp_holds]
  refine imp_congr Iff.rfl ?_
  erw [MSO.holds, MSO.imp_holds, MSO.imp_holds]
  have he := first_iff_eval p g a
    (.conj (inSet D U' none) (less p g (some none) none))
    G (bindOne x v) s (tail (GraphFormula.eval p G (s ∘ g)) (s D ∩ s U') x)
    (fun y => by
      erw [MSO.holds,less_iff]
      exact Iff.rfl)
  constructor
  · intro h
    exact ⟨fun hx => (not_congr he).mp (h.1 hx),fun hx => h.2 ((not_congr he).mpr hx)⟩
  · intro h
    exact ⟨fun hx => (not_congr he).mpr (h.mp hx),fun hx => h.mpr ((not_congr he).mp hx)⟩

def test (p : GraphFormula L) (g : L → T) (D U' : T) : MSO U T :=
  .exSet (.conj (alternate p (some ∘ g) (some D) (some U') none)
    (.neg (first p (some ∘ g) none (inSet (some D) (some U') none))))

theorem test_eval (p : GraphFormula L) (g : L → T) (D U' : T)
    (G : Graph) (v : U → G.B) (s : T → Set G.B)
    (h : StrictOn (s D) (GraphFormula.eval p G (s ∘ g))) :
    (test p g D U').holds G.asMatrix v s ↔ (s D ∩ s U').ncard % 2 = 0 := by
  rw [← even_iff (h.subset (show s D ∩ s U' ⊆ s D from Set.inter_subset_left))]
  unfold test
  erw [MSO.holds]
  apply exists_congr
  intro A
  erw [MSO.holds]
  refine and_congr (alternate_eval _ _ _ _ _ G v (bindOne A s)) ?_
  erw [MSO.holds]
  exact not_congr (first_iff_eval _ _ _ _ G v (bindOne A s) _ (fun _ => Iff.rfl))

end Seese.OrderedParity
