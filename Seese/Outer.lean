module

public import Seese.ComparisonTerms
public import Seese.FOPaths

/-! The finite outer search from Section 8.2. The order and the unknown second
    target occur in the correctness proof only. Each finite list of terms is
    selected before the input and the two targets are given. -/

@[expose] public section

namespace Seese.Collision

open Term

variable {C : Set RowMatrix}

/-- A suite of terms for the divisions at a specified depth with a given
    sequence of sides. The columns defining those sides range over the old
    registers. We do not have to decide which side contains a separating row. -/
def Suite (C : Set RowMatrix) {i : ℕ} (bits : Fin i → Bool) (l qs : List Term) : Prop :=
  ∀ M ∈ C, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ b, Same qs M r a b →
    ∀ u : Fin i → M.B, (∀ j, u j ∈ known l M r a) →
      ∃ B ⊆ known qs M r a, ∃ p, 0 < p ∧ ∃ stages,
        DivisionSearch M r a b (region bits M u) B p stages

theorem Suite.enlarge {i : ℕ} {bits : Fin i → Bool} {l qs all : List Term}
    (h : Suite C bits l qs) (sub : qs ⊆ all) : Suite C bits l all := by
  intro M hM r hr a ha b same u hu
  obtain ⟨B,hB,rest⟩ := h M hM r hr a ha b (same_sub same fun _ hq => sub hq) u hu
  exact ⟨B,hB.trans (known_mono (fun _ x => sub x) M r a),rest⟩

/-- All choices of the path bits at a level are handled in a single list. -/
theorem suite_levels
    (divisions : ∀ i (bits : Fin i → Bool) l, ∃ qs, Suite C bits l qs) :
    ∃ L : ℕ → List Term, (∀ i j, i ≤ j → L i ⊆ L j) ∧
      ∀ i (bits : Fin i → Bool), Suite C bits (L i) (L (i+1)) := by
  let step := fun i l qs => ∀ bits : Fin i → Bool, Suite C bits l qs
  have grow (i : ℕ) (l : List Term) : ∃ t, l ⊆ t ∧ step i l t := by
    obtain ⟨qs,hqs⟩ := gather (bitPatterns i) (fun bits qs => Suite C bits l qs)
      (fun bits => divisions i bits l)
    refine ⟨l ++ qs, List.subset_append_left _ _, ?_⟩
    intro bits
    obtain ⟨s,sub,hs⟩ := hqs bits (mem_bitPatterns bits)
    exact hs.enlarge (sub.trans (List.subset_append_right _ _))
  obtain ⟨L,_,mono,h⟩ := ladder step grow []
  exact ⟨L,mono,h⟩

/-- The trial list uses only the single-entry test. Its threshold is
    independent of the depth and the formulas used inside the divisions. -/
def RowTrials (C : Set RowMatrix) (q : ℕ) : Prop :=
  ∀ l : List Term, ∃ l' : List Term, ∀ M ∈ C, ∀ r, Function.Injective r →
    ∀ a, ∀ n (e : Fin n → Σ _ : Bool, M.B), (∀ j, (e j).2 ∈ known l M r a) →
      KnowsTrials (Separated M) (RowTest M) e q (known l' M r a)


/-- Take the first 2q levels and append the trials on the columns found
    there. For targets with identical records this supplies all the calls
    required by the combinatorial path argument. -/
theorem path_terms {q : ℕ} (trials : RowTrials C q)
    (divisions : ∀ i (bits : Fin i → Bool) l, ∃ qs, Suite C bits l qs) :
    ∃ qs, ∀ M ∈ C, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ b,
      Same qs M r a b → ∃ A, PathSearch M r a b (known qs M r a) q A := by
  obtain ⟨L,mono,levels⟩ := suite_levels divisions
  obtain ⟨extra,hTrials⟩ := trials (L (2*q))
  let qs := L (2*q) ++ extra
  refine ⟨qs, ?_⟩
  intro M hM r hr a ha b same
  let A (i : ℕ) := known (L (i+1)) M r a
  have sub (i : ℕ) (hi : i < 2*q) : L (i+1) ⊆ qs :=
    (mono _ _ hi).trans (List.subset_append_left _ _)
  refine ⟨A, fun i hi => known_mono (fun _ x => sub i hi x) M r a, ?_, ?_⟩
  · intro i hi F reg
    obtain ⟨bits,u,hu,eq⟩ := reg.presentation
    rw [eq]
    refine levels i bits M hM r hr a ha b (same_sub same fun _ h => sub i hi h) u ?_
    intro j
    exact known_mono (fun _ h => mono (j.val+1) i j.isLt h) M r a (hu j)
  · intro e he _ i y hy
    have pool : ∀ j, (e j).2 ∈ known (L (2*q)) M r a :=
      fun j => known_mono (fun _ h => mono (j.val+1) _ j.isLt h) M r a (he j).1
    obtain ⟨k,x,d,rect,hd⟩ := hTrials M hM r hr.1 a _ e pool i y hy
    exact ⟨k,x,d,rect, fun j t =>
      known_mono (fun _ h => List.mem_append.mpr (Or.inr h)) M r a (hd j t)⟩

/-- An orientation of the targets chosen solely for the proof. -/
theorem orient {M : RowMatrix} {r : M.B → ℕ} {a b : M.B} (hr : M.ActivationOrder r)
    (ha : a ∈ M.V) (hb : b ∈ M.V) (ne : a ≠ b) :
    ∃ t, Pair M r a b t ∨ Pair M r b a t := by
  obtain ⟨t,ta,tb,diff⟩ := hr.separates ha hb ne
  refine ⟨t, ?_⟩
  by_cases ea : M.E t a
  · have eb : ¬ M.E t b := fun h => diff ⟨fun _ => h, fun _ => ea⟩
    exact .inr ⟨hr.1,hb,ha,tb,ta,bit_zero.mpr eb,bit_one.mpr ea⟩
  · have eb : M.E t b := Classical.byContradiction fun h =>
      diff ⟨fun e => (ea e).elim, fun e => (h e).elim⟩
    exact .inl ⟨hr.1,ha,hb,ta,tb,bit_zero.mpr ea,bit_one.mpr eb⟩

theorem separates_of_search {q : ℕ} (pos : 0 < q) (trials : RowTrials C q)
    (divisions : ∀ i (bits : Fin i → Bool) l, ∃ qs, Suite C bits l qs) :
    ∃ l, Term.Separates l C := by
  obtain ⟨qs,hs⟩ := path_terms trials divisions
  refine ⟨qs, ?_⟩
  intro M hM r hr a ha b hb same
  by_contra ne
  obtain ⟨t,h | h⟩ := orient hr ha hb ne
  · obtain ⟨_,calls⟩ := hs M hM r hr a ha b same
    exact h.impossible pos calls (known_agree same)
  · obtain ⟨_,calls⟩ := hs M hM r hr b hb a (same_symm same)
    exact h.impossible pos calls (known_agree (same_symm same))

end Seese.Collision
