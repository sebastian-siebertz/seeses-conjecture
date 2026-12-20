module

public import Seese.MatchingLiterature

/-! Section 4.2. A single formula extracts a matching from any of the three
matrix patterns. Only row, column and complement marks need to be added. -/

@[expose] public section

namespace Seese
namespace Match

def eval {L : Type} (φ : GraphFormula L) (M : RowMatrix) (s : L → Set M.B) (x y : M.B) :=
  φ.holds M (fun b => if b then y else x) s

variable {L V S B : Type} {h : ℕ}

def applyAt (φ : GraphFormula L) (x y : V) (m : L → S) : MSO V S :=
  .rename φ (fun i => if i then y else x) m

theorem applyAt_iff (φ : GraphFormula L) (x y : V) (m : L → S)
    (G : RowMatrix) (v : V → G.B) (s : S → Set G.B) :
    (applyAt φ x y m).holds G v s ↔
      eval φ G (s ∘ m) (v x) (v y) := by
  change φ.holds G (fun i => v (if i then y else x)) (s ∘ m) ↔ _
  simp [apply_ite,eval]

/-- Three additional marks. The first is constant on the chosen rows and
tells us whether we should complement the entries. -/
abbrev MatrixMarks (L : Type) := L ⊕ Option Bool

def entry (φ : GraphFormula L) (x y : V) : MSO V (MatrixMarks L) :=
  let E := applyAt φ x y Sum.inl
  let direct := MSO.neg (MSO.mem x (.inr none))
  .conj (.imp E direct) (.imp direct E)

def signed (φ : GraphFormula L) (G : RowMatrix) (s : MatrixMarks L → Set G.B)
    (x y : G.B) : Prop :=
  eval φ G (s ∘ Sum.inl) x y ↔ x ∉ s (.inr none)

theorem entry_iff (φ : GraphFormula L) (x y : V)
    (G : RowMatrix) (v : V → G.B) (s : MatrixMarks L → Set G.B) :
    (entry φ x y).holds G v s ↔ signed φ G s (v x) (v y) := by
  simp only [entry,MSO.holds,MSO.imp_holds,applyAt_iff,signed]
  exact iff_iff_implies_and_implies.symm

/-- Among columns containing the row, select the one with the least
neighborhood on the marked rows. -/
def diagonal (φ : GraphFormula L) : GraphFormula (MatrixMarks L) :=
  .conj (entry φ false true)
    (.all (.imp (.mem none (.inr (some true)))
      (.imp (entry φ (some false) none)
        (.all (.imp (.mem none (.inr (some false)))
          (.imp (entry φ none (some (some true))) (entry φ none (some none))))))))

def Least (A : B → B → Prop) (X Y : Set B) (x y : B) : Prop :=
  A x y ∧ ∀ z ∈ Y, A x z → ∀ w ∈ X, A w y → A w z

theorem diagonal_iff (φ : GraphFormula L) (G : RowMatrix) (s : MatrixMarks L → Set G.B)
    (x y : G.B) :
    eval (diagonal φ) G s x y ↔
      Least (signed φ G s) (s (.inr (some false))) (s (.inr (some true))) x y := by
  unfold eval diagonal
  simp only [MSO.holds,MSO.all_holds,MSO.imp_holds,entry_iff,Least]
  rfl

theorem least_iff {A : B → B → Prop} {u v : Fin h → B}
    (pat : (∀ i j, A (u i) (v j) ↔ i = j) ∨ (∀ i j, A (u i) (v j) ↔ i ≤ j))
    (i j : Fin h) :
    Least A (Set.range u) (Set.range v) (u i) (v j) ↔ i = j := by
  rcases pat with eq | le
  · refine ⟨fun h => (eq i j).mp h.1,?_⟩
    rintro rfl
    refine ⟨(eq i i).mpr rfl,?_⟩
    rintro _ ⟨k,rfl⟩ hik
    rw [← (eq _ _).mp hik]
    exact fun _ _ h => h
  · constructor
    · rintro ⟨hij,sub⟩
      exact le_antisymm ((le _ _).mp hij) ((le j i).mp
        (sub (v i) ⟨i,rfl⟩ ((le i i).mpr le_rfl) (u j) ⟨j,rfl⟩ ((le j j).mpr le_rfl)))
    rintro rfl
    refine ⟨(le i i).mpr le_rfl,?_⟩
    rintro _ ⟨k,rfl⟩ hik _ ⟨m,rfl⟩ hmi
    exact (le m k).mpr (le_trans ((le _ _).mp hmi) ((le _ _).mp hik))

end Match

open Match in
/-- Lemma 12. The output formula is fixed before the matching size. -/
theorem matrix_matching (ding : Literature.Ding) {L : Type} [Finite L] (φ : GraphFormula L) :
    ∃ (L' : Type) (_ : Finite L') (ψ : GraphFormula L'), ∀ h : ℕ, ∃ s : ℕ,
      ∀ (G : Graph) (w : L → Set G.B) (X Y : Set G.B), Disjoint X Y → AtLeast X s →
        (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' →
          ∃ y ∈ Y, ¬ (GraphFormula.eval φ G w x y ↔ GraphFormula.eval φ G w x' y)) →
        Available ψ G X Y h := by
  refine ⟨MatrixMarks L,inferInstance,diagonal φ,?_⟩
  intro h
  obtain ⟨s,pattern⟩ := ding.apply h
  refine ⟨s,?_⟩
  intro G w X Y disj size distinct
  obtain ⟨u,v,hu,hv,hx,hy,pat⟩ := pattern (GraphFormula.eval φ G w) X Y disj size distinct
  let marks := fun c : Set G.B => Sum.elim w
    (bindOne c (fun b : Bool => if b then Set.range v else Set.range u))
  have norm : ∃ c : Set G.B,
      (∀ i j, signed φ G.asMatrix (marks c) (u i) (v j) ↔ i = j) ∨
      (∀ i j, signed φ G.asMatrix (marks c) (u i) (v j) ↔ i ≤ j) := by
    have eq (c : Set G.B) (i j : Fin h) :
        signed φ G.asMatrix (marks c) (u i) (v j) ↔
          (GraphFormula.eval φ G w (u i) (v j) ↔ u i ∉ c) := Iff.rfl
    rcases pat with pos | neg | tri
    · exact ⟨∅,Or.inl (fun i j => by rw [eq,pos]; simp)⟩
    · exact ⟨Set.univ,Or.inl (fun i j => by rw [eq,neg]; simp)⟩
    · exact ⟨∅,Or.inr (fun i j => by rw [eq,tri]; simp)⟩
  obtain ⟨c,hc⟩ := norm
  refine ⟨marks c,u,v,hu,hv,hx,hy,?_⟩
  intro i j
  exact (diagonal_iff φ G.asMatrix (marks c) (u i) (v j)).trans (least_iff hc i j)

end Seese
