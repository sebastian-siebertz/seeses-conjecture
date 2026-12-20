module

public import Seese.FiniteRamsey

/-! The three patterns in a binary matrix with many distinct rows.

For each pair of rows choose a column distinguishing them. Color a triple
of rows by how the first reads the column of the last pair, and how the
last reads the column of the first pair. In a homogeneous list split the
rows into consecutive pairs. Each pair can choose its own diagonal entry,
while all entries strictly above the diagonal agree and all entries
strictly below it agree. -/

@[expose] public section

namespace Seese
namespace MatrixPatterns

variable {B : Type} {h N : ℕ} {A : B → B → Prop} {X Y : Set B}

def Pattern (A : B → B → Prop) (u v : Fin h → B) : Prop :=
  (∀ i j, A (u i) (v j) ↔ i = j) ∨ (∀ i j, A (u i) (v j) ↔ i ≠ j) ∨
    (∀ i j, A (u i) (v j) ↔ i ≤ j)

theorem Pattern.injective {u v : Fin h → B} (pat : Pattern A u v) :
    Function.Injective u ∧ Function.Injective v := by
  have diag (i j : Fin h) : A (u i) (v i) ↔ A (u j) (v j) := by
    rcases pat with p | p | p <;> simp [p]
  have upper (i j : Fin h) (e : A (u i) (v i) ↔ A (u i) (v j)) : i ≤ j := by
    rcases pat with p | p | p <;> simp [p] at e <;> first | exact e | exact le_of_eq e
  constructor
  · have le (i j) (eq : u i = u j) : i ≤ j := upper i j (by rw [diag i j,eq])
    exact fun i j eq => le_antisymm (le i j eq) (le j i eq.symm)
  exact fun i j eq => le_antisymm (upper i j (by rw [eq])) (upper j i (by rw [eq]))

/-- Reverse both lists when the ones are on and below the diagonal. -/
theorem orient {u v : Fin h → B} {p q : Prop}
    (hu : ∀ i, u i ∈ X) (hv : ∀ i, v i ∈ Y)
    (diag : ∀ i, A (u i) (v i) ↔ ¬ (p ∧ q))
    (off : ∀ i j, i < j → (A (u i) (v j) ↔ p) ∧ (A (u j) (v i) ↔ q)) :
    ∃ a b : Fin h → B, (∀ i, a i ∈ X) ∧ (∀ i, b i ∈ Y) ∧ Pattern A a b := by
  by_cases hp : p
  · by_cases hq : q
    · refine ⟨u,v,hu,hv,Or.inr (Or.inl ?_)⟩
      intro i j
      rcases lt_trichotomy i j with lt | rfl | gt
      · exact iff_of_true ((off i j lt).1.mpr hp) lt.ne
      · simp [diag,hp,hq]
      exact iff_of_true ((off j i gt).2.mpr hq) gt.ne'
    refine ⟨u,v,hu,hv,Or.inr (Or.inr ?_)⟩
    intro i j
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact iff_of_true ((off i j lt).1.mpr hp) lt.le
    · simp [diag,hq]
    exact iff_of_false (fun h => hq ((off j i gt).2.mp h)) gt.not_ge
  by_cases hq : q
  · refine ⟨u ∘ Fin.rev,v ∘ Fin.rev,fun i => hu _,fun i => hv _,Or.inr (Or.inr ?_)⟩
    intro i j
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact iff_of_true ((off _ _ (Fin.rev_lt_rev.mpr lt)).2.mpr hq) lt.le
    · simp [diag,hp]
    exact iff_of_false (fun h => hp ((off _ _ (Fin.rev_lt_rev.mpr gt)).1.mp h)) gt.not_ge
  refine ⟨u,v,hu,hv,Or.inl ?_⟩
  intro i j
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact iff_of_false (fun h => hp ((off i j lt).1.mp h)) lt.ne
  · simp [diag,hp]
  exact iff_of_false (fun h => hq ((off j i gt).2.mp h)) gt.ne'

def triple (a b c : Fin N) : Fin 3 → Fin N :=
  prepend a (prepend b (prepend c Fin.elim0))

theorem triple_strict {a b c : Fin N} (h : a < b) (k : b < c) : StrictMono (triple a b c) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    have eq : i = 0 := Subsingleton.elim _ _
    rw [eq]
    exact k

def first (i : Fin h) : Fin (2*h) := ⟨2*i.val,by omega⟩
def second (i : Fin h) : Fin (2*h) := ⟨2*i.val+1,by omega⟩

theorem ordered (i : Fin h) : first i < second i := Nat.lt_succ_self _

theorem apart {i j : Fin h} (e : i < j) : second i < first j := by
  simp only [Fin.lt_def,first,second]
  omega

theorem choose_entry {p q r : Prop} (d : ¬ (p ↔ q)) : (p ↔ r) ∨ (q ↔ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all

theorem select (a : Fin (2*h) → B) (v : Fin h → B) {p q : Prop}
    (ha : ∀ i, a i ∈ X) (hv : ∀ i, v i ∈ Y)
    (diag : ∀ i, ¬ (A (a (first i)) (v i) ↔ A (a (second i)) (v i)))
    (up : ∀ i j, i < first j → (A (a i) (v j) ↔ p))
    (down : ∀ i j, second i < j → (A (a j) (v i) ↔ q)) :
    ∃ u v : Fin h → B, (∀ i, u i ∈ X) ∧ (∀ i, v i ∈ Y) ∧ Pattern A u v := by
  have pick (i : Fin h) : ∃ t, first i ≤ t ∧ t ≤ second i ∧ (A (a t) (v i) ↔ ¬ (p ∧ q)) := by
    rcases choose_entry (r := ¬ (p ∧ q)) (diag i) with h | h
    · exact ⟨first i,le_rfl,(ordered i).le,h⟩
    exact ⟨second i,(ordered i).le,le_rfl,h⟩
  choose t ht using pick
  refine orient (u := a ∘ t) (fun _ => ha _) hv (fun i => (ht i).2.2) ?_
  intro i j lt
  exact ⟨up _ _ (lt_of_le_of_lt (ht i).2.1 (apart lt)),
    down _ _ (lt_of_lt_of_le (apart lt) (ht j).1)⟩

end MatrixPatterns

open MatrixPatterns in
theorem provedDing : Literature.Ding := by
  constructor
  intro h
  obtain ⟨N,hom⟩ := provedRamsey.apply (Prop × Prop) 3 (2*h)
  refine ⟨N,?_⟩
  intro B _ A X Y _ large diff
  obtain ⟨x,inj,hx⟩ := large
  have dist (i j : Fin N) : ∃ y : B, i < j → y ∈ Y ∧ ¬ (A (x i) y ↔ A (x j) y) := by
    by_cases h : i < j
    · obtain ⟨y,hy⟩ := diff _ (hx i) _ (hx j) (inj.ne h.ne)
      exact ⟨y,fun _ => hy⟩
    exact ⟨x i,fun lt => (h lt).elim⟩
  choose d hd using dist
  let color := fun e : Fin 3 → Fin N =>
    (A (x (e 0)) (d (e 1) (e 2)),A (x (e 2)) (d (e 0) (e 1)))
  obtain ⟨f,⟨p,q⟩,hf,constant⟩ := hom color
  let v := fun i : Fin h => d (f (first i)) (f (second i))
  have hv (i : Fin h) : v i ∈ Y := (hd _ _ (hf (ordered i))).1
  have diagonal (i) := (hd _ _ (hf (ordered i))).2
  have up (i j) (lt : i < first j) : A (x (f i)) (v j) ↔ p := by
    have eq := constant _ (triple_strict lt (ordered j))
    exact Iff.of_eq (Prod.mk.inj eq).1
  have down (i j) (lt : second i < j) : A (x (f j)) (v i) ↔ q := by
    have eq := constant _ (triple_strict (ordered i) lt)
    exact Iff.of_eq (Prod.mk.inj eq).2
  obtain ⟨u,w,hu,hw,pat⟩ := select (x ∘ f) v (fun _ => hx _) hv diagonal up down
  exact ⟨u,w,pat.injective.1,pat.injective.2,hu,hw,pat⟩

end Seese
