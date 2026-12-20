module

public import Seese.FiniteTests
public import Seese.Agreement
public import Seese.Activation

/-! Section 8, Lemma 22. We ask for the first earlier row ruling out a rival
that is still possible. The only other calls are trials from Lemma 21. -/

@[expose] public section

namespace Seese

namespace Rival

open Collision

variable {M : RowMatrix} {U : Type} {n p : ℕ}

/-- A row is eligible exactly when it can rule out a surviving rival.
The number of earlier examples is fixed at this step. -/
def Eligible (M : RowMatrix) (a : M.B) (D : M.B → Prop)
    (v : Fin n → M.B) (y : M.B) : Prop :=
  ∃ z, D z ∧ bit M y z ≠ bit M y a ∧ ∀ j, bit M (v j) z = bit M (v j) a

/-- Each row in the sequence is the first earlier answer to its own question. -/
def Prefix (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (D : M.B → Prop)
    (v : Fin n → M.B) : Prop :=
  ∀ j, r (v j) < r a ∧
    Eligible M a D (fun s : Fin j.val => v ⟨s.val,Nat.lt_trans s.isLt j.isLt⟩) (v j) ∧
    ∀ y, Eligible M a D (fun s : Fin j.val => v ⟨s.val,Nat.lt_trans s.isLt j.isLt⟩) y →
      r (v j) ≤ r y

/-- If the sequence has length less than the budget, the next answer was empty. -/
def Stopped (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (D : M.B → Prop)
    (v : Fin n → M.B) : Prop :=
  ¬ ∃ y, r y < r a ∧ Eligible M a D v y

/-- Tests are indexed by the bit we want the rival to have. -/
def test (M : RowMatrix) (i : Bool) (y z : M.B) : Prop := bit M y z ≠ i

noncomputable def examples (M : RowMatrix) (a : M.B) (v : Fin n → M.B) :
    Fin n → Σ _ : Bool, M.B :=
  fun j => ⟨bit M (v j) a, v j⟩

variable {r : M.B → ℕ} {a : M.B} {D : M.B → Prop} {v : Fin n → M.B}
    {R : U → M.B → Prop} {u : U} {known : Set M.B}

theorem Prefix.useful (h : Prefix M r a (R u) v) :
    ∀ j, Useful R (test M) (examples M a v) u j := by
  intro j
  obtain ⟨z,hz,hne,hbefore⟩ := (h j).2.1
  refine ⟨z,hz,hne,?_⟩
  intro i hi hrej
  exact hrej (hbefore ⟨i.val,hi⟩)

/-- The early stopping condition says that all rivals are distinguished. -/
theorem Stopped.distinguishes (stop : Stopped M r a D v)
    (act : M.ActivationOrder r) (ha : a ∈ M.V)
    (rivals : ∀ z, D z → z ∈ M.V ∧ z ≠ a) :
    ∀ z, D z → ∃ j, bit M (v j) a ≠ bit M (v j) z := by
  intro z hz
  obtain ⟨hz',hne⟩ := rivals z hz
  obtain ⟨y,hy,_,hdiff⟩ := act.separates ha hz' hne.symm
  have hbit : bit M y z ≠ bit M y a := by
    intro heq
    apply hdiff
    rw [← bit_one,← bit_one,heq]
  apply Classical.byContradiction
  intro h
  exact stop ⟨y,hy,z,hz,hbit,fun j => (Classical.byContradiction fun hn =>
    h ⟨j,Ne.symm hn⟩)⟩

/-- A row can be appended without changing any of the earlier questions. -/
theorem Prefix.snoc (h : Prefix M r a D v) {y : M.B}
    (hy : r y < r a) (eligible : Eligible M a D v y)
    (first : ∀ t, Eligible M a D v t → r y ≤ r t) :
    Prefix M r a D (Fin.lastCases (motive := fun _ => M.B) y v) := by
  intro j
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    have eq : (fun s : Fin (Fin.last n).val =>
        Fin.lastCases (motive := fun _ => M.B) y v
          ⟨s.val,Nat.lt_trans s.isLt (Fin.last n).isLt⟩) = v := by
      funext s
      exact Fin.lastCases_castSucc s
    rw [eq]
    exact ⟨hy,eligible,first⟩
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    have eq : (fun s : Fin j.castSucc.val =>
        Fin.lastCases (motive := fun _ => M.B) y v
          ⟨s.val,Nat.lt_trans s.isLt j.castSucc.isLt⟩) =
        (fun s : Fin j.val => v ⟨s.val,Nat.lt_trans s.isLt j.isLt⟩) := by
      funext s
      exact Fin.lastCases_castSucc ⟨s.val,Nat.lt_trans s.isLt j.isLt⟩
    rw [eq]
    exact h j

private theorem first_exists {P : M.B → Prop} (y : M.B) (hy : P y) (r : M.B → ℕ) :
    ∃ t, P t ∧ ∀ z, P z → r t ≤ r z := by
  have aux : ∀ n : ℕ, ∀ w, P w → r w ≤ n → ∃ t, P t ∧ ∀ z, P z → r t ≤ r z := by
    intro n
    induction n with
    | zero =>
      intro w hw hn
      exact ⟨w,hw,fun z _ => Nat.le_trans hn (Nat.zero_le _)⟩
    | succ n ih =>
      intro w hw hn
      by_cases h : ∃ z, P z ∧ r z < r w
      · obtain ⟨z,hz,lt⟩ := h
        exact ih z hz (by omega)
      exact ⟨w,hw,fun z hz => Nat.le_of_not_gt fun lt => h ⟨z,hz,lt⟩⟩
  exact aux (r y) y hy (Nat.le_refl _)

/-- We need at most k calls to the earlier-row question. -/
theorem prefix_exists (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (D : M.B → Prop) (k : ℕ) :
    ∃ (n : ℕ) (v : Fin n → M.B), n ≤ k ∧ Prefix M r a D v ∧
      (Stopped M r a D v ∨ n = k) := by
  induction k with
  | zero => exact ⟨0, Fin.elim0, Nat.le_refl _, fun j => Fin.elim0 j, Or.inr rfl⟩
  | succ k ih =>
    obtain ⟨n,v,hle,hpref,hend⟩ := ih
    by_cases h : Stopped M r a D v
    · exact ⟨n,v,Nat.le_succ_of_le hle,hpref,Or.inl h⟩
    have eq := hend.resolve_left h
    obtain ⟨y,hy,he⟩ := Classical.byContradiction h
    obtain ⟨t,ht,first⟩ := first_exists (P := Eligible M a D v) y he r
    have lt := Nat.lt_of_le_of_lt (first _ he) hy
    exact ⟨n+1,_,Nat.succ_le_succ hle,hpref.snoc lt ht first,Or.inr (congrArg Nat.succ eq)⟩

/-- Every execution either stops early or reaches the threshold and runs
the first-kind questions for the trials. We may know additional vertices. -/
def Answers (M : RowMatrix) (r : M.B → ℕ) (a : M.B)
    (R : U → M.B → Prop) (u : U) (p : ℕ) (known : Set M.B) : Prop :=
  ∃ (n : ℕ) (v : Fin n → M.B), n ≤ 2*p ∧ Prefix M r a (R u) v ∧
    (∀ j, v j ∈ known) ∧ (Stopped M r a (R u) v ∨
      (n = 2*p ∧ KnowsTrials R (test M) (examples M a v) p known))

/-- The answers in the second alternative are earlier rows. -/
theorem Answers.correct (h : Answers M r a R u p known)
    (hp : 0 < p) (act : M.ActivationOrder r) (ha : a ∈ M.V)
    (rivals : ∀ z, R u z → z ∈ M.V ∧ z ≠ a) :
    (∃ c ∈ known, R u c) ∨ ∃ S : Set M.B, S ⊆ known ∧
      (∀ y ∈ S, r y < r a) ∧ ∀ z, R u z → ∃ y ∈ S, bit M y a ≠ bit M y z := by
  obtain ⟨n,v,_,pref,hv,hend⟩ := h
  rcases hend with stop | ⟨eq,trials⟩
  · right
    refine ⟨Set.range v,?_,?_,?_⟩
    · rintro _ ⟨j,rfl⟩
      exact hv j
    · rintro _ ⟨j,rfl⟩
      exact (pref j).1
    intro z hz
    obtain ⟨j,hj⟩ := stop.distinguishes act ha rivals z hz
    exact ⟨v j,⟨j,rfl⟩,hj⟩
  · left
    obtain ⟨z,hz,hR,_⟩ := useful_hit [true,false] (by intro i; cases i <;> simp)
      (by omega) (by simpa using eq.ge) trials pref.useful
    exact ⟨z,hz,hR⟩

/-- A bound for the rows found and all trial entries. -/
def budget (p : ℕ) : ℕ := 2*p + 2*((2*p)^p * (p*p))

theorem exists_answers (r : M.B → ℕ) (a : M.B) (u : U)
    (excl : ∀ i, ¬ HasPattern R (test M i) p p) :
    ∃ l : List M.B, l.length ≤ budget p ∧ Answers M r a R u p {z | z ∈ l} := by
  obtain ⟨n,v,hle,hpref,hend⟩ := prefix_exists M r a (R u) (2*p)
  rcases hend with stop | eq
  · refine ⟨List.ofFn v,?_,n,v,hle,hpref,?_,Or.inl stop⟩
    · rw [List.length_ofFn,budget]
      omega
    · intro j
      exact List.mem_ofFn.mpr ⟨j,rfl⟩
  subst n
  obtain ⟨l,hsize,_,htrial⟩ := exists_trial_list [true,false]
    (by intro i; cases i <;> simp) excl (examples M a v)
  refine ⟨List.ofFn v ++ l,?_,_,v,hle,hpref,?_,Or.inr ⟨rfl,?_⟩⟩
  · rw [List.length_append,List.length_ofFn]
    exact Nat.add_le_add_left hsize _
  · intro j
    exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · intro i y sample
    obtain ⟨h,x,d,rect,hd⟩ := htrial i y sample
    exact ⟨h,x,d,rect,fun r s => List.mem_append.mpr (Or.inr (hd r s))⟩

/-- A single entry test suffices for all trials in the rival search. -/
def entry (i : Bool) : TestFormula :=
  ⟨1, if i then .neg (.entry 1 0) else .entry 1 0⟩

theorem entry_spec (i : Bool) (y z : M.B) :
    (entry i).formula.test M (fun _ => y) z ↔ test M i y z := by
  cases i <;> simp [entry,FO.test,FO.holds,prepend,test] <;> rfl

theorem uniform_exclusion {m : ℕ} {C : Set RowMatrix} (hC : SquareExclusion C)
    (R : FO 0 (m+1)) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ i, ¬ HasPattern (R.test M) (test M i) p p := by
  obtain ⟨p,hp,hexcl⟩ := hC.common R entry [true,false]
  refine ⟨p,hp,?_⟩
  rintro M hM i ⟨x,y,d,rect⟩
  apply hexcl M hM i (by cases i <;> simp)
  refine ⟨x,fun s _ => y s,d,?_⟩
  intro r s
  obtain ⟨hr,ht,hrs,hts⟩ := rect r s
  exact ⟨hr,(entry_spec i _ _).mpr ht,hrs,
    fun s' hs ht' => hts s' hs ((entry_spec i _ _).mp ht')⟩

/-- Lemma 22, combinatorial search with first-order input. The test R may
mention the target using one of its parameter slots. Its arity and syntax
are fixed in advance. The answer predicate records only the operations of
the search, and the correctness statement applies to every such execution. -/
theorem uniform_rival {m : ℕ} {C : Set RowMatrix} (hC : SquareExclusion C)
    (R : FO 0 (m+1)) :
    ∃ p : ℕ, 0 < p ∧ ∀ M ∈ C, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ u,
      (∀ z, R.test M u z → z ∈ M.V ∧ z ≠ a) →
      (∃ l : List M.B, l.length ≤ budget p ∧
        Answers M r a (R.test M) u p {z | z ∈ l}) ∧
      ∀ known, Answers M r a (R.test M) u p known →
        (∃ c ∈ known, R.test M u c) ∨ ∃ S : Set M.B, S ⊆ known ∧
          (∀ y ∈ S, r y < r a) ∧ ∀ z, R.test M u z → ∃ y ∈ S, bit M y a ≠ bit M y z := by
  obtain ⟨p,hp,hexcl⟩ := uniform_exclusion hC R
  exact ⟨p,hp,fun M hM r act a ha u rivals =>
    ⟨exists_answers r a u (hexcl M hM),fun _ h => h.correct hp act ha rivals⟩⟩

end Rival
end Seese
