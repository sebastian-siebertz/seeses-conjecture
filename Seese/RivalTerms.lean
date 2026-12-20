module

public import Seese.RivalTrials
public import Seese.RestrictionTerms

/-! Term implementation of the earlier-row questions of Lemma 22. -/

@[expose] public section

namespace Seese.Rival

open Term Collision

variable {I : Type} [Finite I]
  {R : ∀ M : RowMatrix, (Option I → M.B) → M.B → Prop}

/-- Unroll the next query with one slot for each earlier example and one
    slot for each known defining parameter of the rival test. -/
theorem next_terms (hR : FO.DefTest R) (l : List Term) (n : ℕ) :
    ∃ qs : List Term,
      ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (w : I → M.B), (∀ i, w i ∈ known l M r a) →
      ∀ (u : Fin n → M.B), (∀ i, u i ∈ known l M r a) →
      ∀ y, r y < r a → Eligible M a (R M (bindOne a w)) u y →
        (∀ z, Eligible M a (R M (bindOne a w)) u z → r y ≤ r z) →
        y ∈ known qs M r a := by
  let f : Option I → Option (I ⊕ Fin n) := Option.map Sum.inl
  let g : Fin n → Option (I ⊕ Fin n) := some ∘ Sum.inr
  obtain ⟨qs, choose⟩ := collect_query (eligible_fo (hR.reindex f) none g) true l
  refine ⟨qs, ?_⟩
  intro M r hr a w hw u hu y hy eligible least
  have input : ∀ i, Sum.elim w u i ∈ known l M r a := by
    rintro (i | j)
    · exact hw i
    exact hu j
  have eq : bindOne a (Sum.elim w u) ∘ f = bindOne a w := by
    funext j
    cases j <;> rfl
  apply choose M r a _ input y
  change Starts r {z | Eligible M a (R M (bindOne a (Sum.elim w u) ∘ f)) u z ∧
    (true = true → r z < r a)} y
  rw [eq]
  refine ⟨⟨eligible, fun _ => hy⟩, ?_⟩
  intro z hz ne
  exact Nat.lt_of_le_of_ne (least z hz.1) (fun h => ne (hr h.symm))

/-- The first k terms of any execution of the rival search can be obtained
    together, with the same bound for every matrix and every target. -/
theorem prefix_terms (hR : FO.DefTest R) (l : List Term) (k : ℕ) :
    ∃ qs : List Term, l ⊆ qs ∧
      ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (w : I → M.B), (∀ i, w i ∈ known l M r a) →
      ∀ (n : ℕ) (u : Fin n → M.B), Prefix M r a (R M (bindOne a w)) u →
      ∀ j, j.val < k → u j ∈ known qs M r a := by
  induction k with
  | zero => exact ⟨l, fun _ h => h, fun _ _ _ _ _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨s, sub, prev⟩ := ih
    obtain ⟨t, next⟩ := next_terms hR s k
    refine ⟨s ++ t, sub.trans (List.subset_append_left _ _), ?_⟩
    intro M r hr a w hw n u pre j hj
    have old := prev M r hr a w hw n u pre
    by_cases earlier : j.val < k
    · exact known_mono (fun _ h => List.mem_append.mpr (.inl h)) M r a (old j earlier)
    have eq : k = j.val := by omega
    subst k
    let v := fun i : Fin j.val => u ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
    have hv (i : Fin j.val) : v i ∈ known s M r a := old _ i.isLt
    have hw' (i : I) := known_mono (fun _ h => sub h) M r a (hw i)
    obtain ⟨before, eligible, least⟩ := pre j
    exact known_mono (fun _ h => List.mem_append.mpr (.inr h)) M r a
      (next M r hr a w hw' v hv _ before eligible least)

/-- Once the threshold has been reached, the trials depend only on the
    earlier rows. They use no parameters identifying the desired rival. -/
theorem answers_from_trials {C : Set RowMatrix} (hR : FO.DefTest R) (l : List Term)
    (p : ℕ)
    (trials : ∀ s : List Term, ∃ t : List Term, ∀ M ∈ C, ∀ r, Function.Injective r →
      ∀ a, ∀ n (e : Fin n → Σ _ : Bool, M.B), (∀ j, (e j).2 ∈ known s M r a) →
        KnowsTrials (R M) (test M) e p (known t M r a)) :
    ∃ qs : List Term, ∀ M ∈ C, ∀ r, Function.Injective r →
      ∀ a, ∀ w : I → M.B, (∀ i, w i ∈ known l M r a) →
      Answers M r a (R M) (bindOne a w) p (known qs M r a) := by
  obtain ⟨s, _, pre⟩ := prefix_terms hR l (2*p)
  obtain ⟨t, ht⟩ := trials s
  refine ⟨s ++ t, ?_⟩
  intro M hM r hr a w hw
  obtain ⟨n, v, bound, hv, done⟩ := prefix_exists M r a (R M (bindOne a w)) (2*p)
  have old (j : Fin n) : v j ∈ known s M r a :=
    pre M r hr a w hw n v hv j (Nat.lt_of_lt_of_le j.isLt bound)
  refine ⟨n, v, bound, hv, fun j =>
    known_mono (fun _ h => List.mem_append.mpr (.inl h)) M r a (old j), ?_⟩
  rcases done with stop | eq
  · exact .inl stop
  refine .inr ⟨eq, ?_⟩
  intro i y sample
  obtain ⟨h, x, d, rect, hd⟩ :=
    ht M hM r hr a n (examples M a v) old i y sample
  exact ⟨h, x, d, rect, fun j k =>
    known_mono (fun _ h => List.mem_append.mpr (.inr h)) M r a (hd j k)⟩

/-- Specialize to the templates that test whether a rival is a minimizer. -/
theorem answer_terms {C : Set RowMatrix} (hC : SquareExclusion C)
    (l : List Term) (t : Template) :
    ∃ qs, Searches C l t qs := by
  obtain ⟨p, hp, trials⟩ := trial_terms hC t.fo
  obtain ⟨qs, answers⟩ := answers_from_trials (C := C) t.fo l p trials
  refine ⟨qs, ?_⟩
  intro M hM r act a ha v hv proper
  rcases (answers M hM r act.1 a v hv).correct hp act ha proper with found | sep
  · exact .inl found
  obtain ⟨S, sub, _, hs⟩ := sep
  refine .inr ⟨S, sub, ?_⟩
  intro z hz agree
  obtain ⟨y, mem, diff⟩ := hs z hz
  exact diff (agree y mem)

end Seese.Rival
