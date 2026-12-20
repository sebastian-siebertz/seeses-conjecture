module

public import Seese.ComparisonTerms
public import Seese.FOPool

/-! Section 8.2. A finite list of terms for the next restriction round.
The first-order templates may grow from round to round. Only the parameters
of the templates vary with the particular matrix. -/
@[expose] public section

namespace Seese.Collision

open FO Term

/-- The two conclusions of Lemma 22, stated for a template. -/
def Searches (C : Set RowMatrix) (l : List Term) (t : Template) (qs : List Term) : Prop :=
  ∀ M ∈ C, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ v : Fin t.arity → M.B,
    (∀ i, v i ∈ known l M r a) →
    (∀ z, t.D M a v z → z ∈ M.V ∧ z ≠ a) →
      (∃ c ∈ known qs M r a, t.D M a v c) ∨
      ∃ S ⊆ known qs M r a, ∀ z, t.D M a v z → ¬ Agree M S a z

/-- The registers for a step must work for all pools described from
previous levels of the search. -/
def Restriction {I : Type} (C : Set RowMatrix)
    (F : ∀ M : RowMatrix, (I → M.B) → Set M.B) (i : ℕ) (l qs : List Term) : Prop :=
  ∀ M ∈ C, ∀ r, M.ActivationOrder r → ∀ a ∈ M.V, ∀ b, Same qs M r a b →
    ∀ u : I → M.B, (∀ j, u j ∈ known l M r a) →
    ∀ A : ℕ → Set M.B, (∀ j ≤ i, A j ⊆ known l M r a) →
    ∀ P, Pool M (F M u) a A i P → Round M r a b (F M u) P (known qs M r a)

variable {C : Set RowMatrix} {I : Type} [Finite I]
    {F : ∀ M : RowMatrix, (I → M.B) → Set M.B}

theorem restriction_terms (rivals : ∀ l t, ∃ qs, Searches C l t qs)
    (hf : FO.DefSet F) (i : ℕ) (l : List Term) :
    ∃ qs : List Term, l ⊆ qs ∧ Restriction C F i l qs := by
  obtain ⟨ts,cover⟩ := pool_templates hf l i
  obtain ⟨found,searches⟩ := gather ts (Searches C l) (rivals l)
  obtain ⟨cmp,comparisons⟩ := comparison_terms hf (l ++ found)
  refine ⟨(l ++ found) ++ cmp,
    (List.subset_append_left _ _).trans (List.subset_append_left _ _), ?_⟩
  intro M hm r act a ha b same u hu A hA P hP
  obtain ⟨t,mt,v,kv,spec⟩ := cover M r a u hu A hA P hP
  obtain ⟨out,sub,res⟩ := searches t mt
  have proper : ∀ z, t.D M a v z → z ∈ M.V ∧ z ≠ a := by
    intro z hz
    obtain ⟨zv,y,_,zero,one⟩ := hP.sub ((spec z).mpr hz).1
    refine ⟨zv, ?_⟩
    intro eq
    rw [eq, zero] at one
    contradiction
  have prev := known_mono (l := l) (l' := l ++ found)
    (fun _ x => List.mem_append.mpr (.inl x)) M r a
  have next := known_mono (l := out) (l' := l ++ found)
    (fun _ x => List.mem_append.mpr (.inr (sub x))) M r a
  have left := known_mono (l := l ++ found) (l' := (l ++ found) ++ cmp)
    (fun _ x => List.mem_append.mpr (.inl x)) M r a
  have right := known_mono (l := cmp) (l' := (l ++ found) ++ cmp)
    (fun _ x => List.mem_append.mpr (.inr x)) M r a
  rcases res M hm r act a ha v kv proper with ⟨c,kc,dc⟩ | ⟨S,ks,sep⟩
  · have cmpc := comparisons M r act.1 a b
      (same_sub same (fun _ x => List.mem_append.mpr (.inl x)))
      (same_sub same (fun _ x => List.mem_append.mpr (.inr x)))
      u (fun j => prev (hu j)) c (next kc)
    exact .inl ⟨c, left (next kc), (spec c).mpr dc, cmpc.mono right⟩
  · exact .inr ⟨S, ks.trans (next.trans left), fun z hz => sep z ((spec z).mp hz)⟩


/-- We have one height bound p for the region formula, before choosing
the number and identities of the terms whose values supply parameters. -/
def Trials {I : Type} (C : Set RowMatrix)
    (F : ∀ M : RowMatrix, (I → M.B) → Set M.B) (p : ℕ) (l qs : List Term) : Prop :=
  ∀ M ∈ C, ∀ r, Function.Injective r → ∀ a,
    ∀ u : I → M.B, (∀ j, u j ∈ known l M r a) →
    ∀ e : Fin (4*p) → Σ j, Params M j,
      (∀ j, Available M (known l M r a) (e j)) →
      KnowsTrials (Hidden M (F M u)) (Test M (F M u)) e p (known qs M r a)

theorem Available.mono {M : RowMatrix} {k k' : Set M.B} {e : Σ j, Params M j}
    (h : Available M k e) (sub : k ⊆ k') : Available M k' e := by
  obtain ⟨i,x⟩ := e
  cases i with
  | inl i => exact sub h
  | inr i => exact ⟨sub h.1,sub h.2⟩

/-- Assemble the levels of the inner search. The output list also includes
the terms used in the last comparisons. The set B of candidates for a
division need only include the registers preceding these comparisons. -/
theorem compiled_divisions
    (rivals : ∀ l t, ∃ qs, Searches C l t qs)
    (hf : FO.DefSet F)
    (hidden : ∃ p, 0 < p ∧ ∀ l, ∃ qs, Trials C F p l qs)
    (l : List Term) :
    ∃ qs : List Term, ∀ M ∈ C, ∀ r, M.ActivationOrder r →
      ∀ a ∈ M.V, ∀ b, Same qs M r a b →
      ∀ u : I → M.B, (∀ j, u j ∈ known l M r a) →
        ∃ B ⊆ known qs M r a, ∃ p, 0 < p ∧ ∃ stages, DivisionSearch M r a b (F M u) B p stages := by
  obtain ⟨p,hp,trials⟩ := hidden
  obtain ⟨L,init,inc,steps⟩ := ladder (Restriction C F) (restriction_terms rivals hf) l
  let last := L (4*p)
  obtain ⟨out,hout⟩ := trials last
  obtain ⟨cmp,hcmp⟩ := comparison_terms hf (last ++ out)
  refine ⟨(last ++ out) ++ cmp, ?_⟩
  intro M hm r act a ha b same u hu
  let A := fun i => known (L i) M r a
  let B := known (last ++ out) M r a
  have kin : ∀ i j, i ≤ j → A i ⊆ A j :=
    fun i j h => known_mono (fun _ hx => inc i j h hx) M r a
  have ready : ∀ i, ∀ j, u j ∈ A i := by
    intro i j
    apply kin 0 i (Nat.zero_le _)
    change u j ∈ known (L 0) M r a
    rw [init]
    exact hu j
  have bst : Same (last ++ out) M r a b :=
    same_sub same (fun _ hx => List.mem_append.mpr (.inl hx))
  have sst : Same last M r a b :=
    same_sub bst (fun _ hx => List.mem_append.mpr (.inl hx))
  have left : A (4*p) ⊆ B := known_mono (fun _ hx => List.mem_append.mpr (.inl hx)) M r a
  have right : known out M r a ⊆ B :=
    known_mono (fun _ hx => List.mem_append.mpr (.inr hx)) M r a
  refine ⟨B, known_mono (fun _ hx => List.mem_append.mpr (.inl hx)) M r a,
    p,hp,A,fun i hi => (kin _ _ hi).trans left,?_,?_,?_⟩
  · intro i hi P hP
    have si := same_sub (l' := L (i+1)) sst (fun _ hx => inc _ _ hi hx)
    exact steps i M hm r act a ha b si u (ready i) A (fun j => kin j i) P hP
  · intro es av
    have h := hout M hm r act.1 a u (ready (4*p)) es
      (fun j => (av j).mono (kin (j.val+1) _ j.isLt))
    intro i y sample
    obtain ⟨n,x,d,rect,hd⟩ := h i y sample
    exact ⟨n,x,d,rect,fun j k => right (hd j k)⟩
  · intro c kc _
    have st := same_sub (l' := cmp) same (fun _ hx => List.mem_append.mpr (.inr hx))
    exact (hcmp M r act.1 a b bst st u (fun i => left (ready _ i)) c kc).mono
      (fun x _ => Set.mem_univ x)

end Seese.Collision
