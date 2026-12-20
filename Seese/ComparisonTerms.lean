module

public import Seese.FOCollision
public import Seese.Terms
public import Mathlib.Data.Fintype.Option

/-! Running the questions of Section 8.2 for every available tuple of
parameters. Only the FO tests enter these terms. The agreement inference
belongs to the correctness argument, outside the construction. -/

@[expose] public section

namespace Seese.Collision

open FO Term

variable {M : RowMatrix} {r : M.B → ℕ} {a b : M.B} {l l' : List Term}

theorem known_agree (same : Same l M r a b) : Agree M (known l M r a) a b := by
  rintro y ⟨q,hq,ey⟩
  have he := ((same q hq).2 y ey).1
  have hh : bit M y a = true ↔ bit M y b = true := by rw [bit_one,bit_one,he]
  exact Bool.eq_iff_iff.mpr hh

theorem same_symm (same : Same l M r a b) : Same l M r b a := by
  intro q hq
  obtain ⟨eq,h⟩ := same q hq
  refine ⟨eq.symm, ?_⟩
  intro x hx
  obtain ⟨e,v⟩ := h x (eq.trans hx)
  exact ⟨e.symm,v.symm⟩

theorem Common.mono {B : Type} {r : B → ℕ} {a b : B} {Q : B → B → Prop}
    {A A' : Set B} (h : Common r a b Q A) (sub : A ⊆ A') :
    Common r a b Q A' := by
  obtain ⟨o,ha,hb,hk⟩ := h
  exact ⟨o,ha,hb,fun y hy => sub (hk y hy)⟩

theorem Compared.mono {F A A' : Set M.B} {c : M.B} (h : Compared M r a b F A c)
    (sub : A ⊆ A') : Compared M r a b F A' c :=
  ⟨fun i => (h.parts i).mono sub, fun i he hn => (h.row i he hn).mono sub⟩

private theorem tuples (n : ℕ) (l : List Term) :
    ∃ qs : List (Fin n → Term), ∀ q : Fin n → Term, (∀ i, q i ∈ l) → q ∈ qs := by
  induction n with
  | zero =>
    refine ⟨[Fin.elim0], fun q _ => ?_⟩
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    obtain ⟨qs,hq⟩ := ih
    refine ⟨l.flatMap (fun x => qs.map (prepend x)), ?_⟩
    intro q h
    apply List.mem_flatMap.mpr
    refine ⟨q 0, h 0, List.mem_map.mpr ⟨q ∘ Fin.succ, hq _ (fun i => h i.succ), ?_⟩⟩
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ i => rfl

private theorem earlier_term {n : ℕ} {φ : FO 0 (n+2)} {args : Fin n → Term}
    {u : Fin n → M.B} {Q : M.B → Prop} (inj : Function.Injective r)
    (get : ∀ i, (args i).get M r a = some (u i))
    (spec : ∀ y, φ.test M (prepend a u) y ↔ Q y) :
    Earlier r a Q ((Term.ask true φ args).get M r a) := by
  cases h : (Term.ask true φ args).get M r a with
  | none =>
    rintro ⟨y,hy,qy⟩
    exact (get_none_iff inj get).mp h ⟨y, (spec y).mpr qy, fun _ => hy⟩
  | some y =>
    obtain ⟨⟨hφ,hy⟩,_⟩ := (get_some_iff get).mp h
    exact ⟨hy rfl, (spec y).mp hφ⟩


/-- Ask the early question for every tuple from l. A collision on the larger
list supplies a common answer, even if the answer is the empty register. -/
theorem common_terms {I : Type} [Finite I]
    {R : ∀ M : RowMatrix, (Option I → M.B) → M.B → Prop}
    (hd : FO.DefTest R) (l : List Term) :
    ∃ qs : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ a b, Same l M r a b → Same qs M r a b →
      ∀ w : I → M.B, (∀ i, w i ∈ known l M r a) →
        Common r a b (fun x => R M (bindOne x w)) (known qs M r a) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let f : Option (Option I) → Fin (n+2) :=
    bindOne 0 (bindOne (Fin.succ 0) (fun i => (e i).succ.succ))
  obtain ⟨φ,hφ⟩ := hd (n+2) f
  obtain ⟨qs,full⟩ := tuples n l
  refine ⟨qs.map (Term.ask true φ), ?_⟩
  intro M r hr a b same same' w hw
  let q := fun i => Classical.choose (hw (e.symm i))
  have spec := fun i => Classical.choose_spec (hw (e.symm i))
  have hqa : ∀ i, (q i).get M r a = some ((w ∘ e.symm) i) := fun i => (spec i).2
  have hqb : ∀ i, (q i).get M r b = some ((w ∘ e.symm) i) :=
    fun i => (same _ (spec i).1).1.symm.trans (hqa i)
  have hs : ∀ x y, φ.test M (prepend x (w ∘ e.symm)) y ↔ R M (bindOne x w) y := by
    intro x y
    rw [FO.test,hφ]
    have eq : (prepend y (prepend x (w ∘ e.symm)) ∘ f) ∘ some = bindOne x w := by
      funext i
      cases i with
      | none => rfl
      | some i => simp [prepend,f,bindOne]
    change R M ((prepend y (prepend x (w ∘ e.symm)) ∘ f) ∘ some) y ↔ _
    rw [eq]
  have mem : Term.ask true φ q ∈ qs.map (Term.ask true φ) :=
    List.mem_map.mpr ⟨q, full q (fun i => (spec i).1), rfl⟩
  refine ⟨_, earlier_term hr hqa (hs a), ?_, fun _ eq => ⟨_,mem,eq⟩⟩
  rw [(same' _ mem).1]
  exact earlier_term hr hqb (hs b)


/-- Ask separately for every member of a fixed finite family, then
concatenate the resulting lists of terms. -/
theorem gather {I : Type*} (is : List I) (P : I → List Term → Prop)
    (h : ∀ i, ∃ l, P i l) :
    ∃ qs : List Term, ∀ i ∈ is, ∃ l ⊆ qs, P i l := by
  induction is with
  | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim⟩
  | cons i is ih =>
    obtain ⟨l,hl⟩ := h i
    obtain ⟨qs,hq⟩ := ih
    refine ⟨l ++ qs, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with eq | hj
    · exact ⟨l, List.subset_append_left _ _, eq.symm ▸ hl⟩
    · obtain ⟨s,sub,hs⟩ := hq j hj
      exact ⟨s,sub.trans (List.subset_append_right _ _),hs⟩

variable {I : Type} [Finite I] {F : ∀ M : RowMatrix, (I → M.B) → Set M.B}

private theorem comparisons_for_bit (hf : FO.DefSet F) (l : List Term) (j : Bool) :
    ∃ qs : List Term, ∀ M : RowMatrix, ∀ r : M.B → ℕ, Function.Injective r →
      ∀ a b, Same l M r a b → Same qs M r a b →
      ∀ w : I → M.B, (∀ i, w i ∈ known l M r a) → ∀ c ∈ known l M r a,
        Common r a b (Query M (Side M (F M w) c j)) (known qs M r a) ∧
        Common r a b (RowQuery M (F M w) c j) (known qs M r a) := by
  have large := hf.reindex (J := Option (Option I)) (some ∘ some)
  obtain ⟨u,hu⟩ := common_terms (query_fo (side_fo large (some none) j) none) l
  obtain ⟨v,hv⟩ := common_terms (rowQuery_fo large (some none) j none) l
  refine ⟨u ++ v, ?_⟩
  intro M r hr a b same st w hw c hc
  have ok : ∀ i, bindOne c w i ∈ known l M r a := by
    intro i
    cases i with
    | none => exact hc
    | some i => exact hw i
  have su : ∀ t ∈ u, t ∈ u ++ v := fun _ h => List.mem_append.mpr (.inl h)
  have sv : ∀ t ∈ v, t ∈ u ++ v := fun _ h => List.mem_append.mpr (.inr h)
  exact ⟨(hu M r hr a b same (same_sub st su) _ ok).mono (known_mono su M r a),
    (hv M r hr a b same (same_sub st sv) _ ok).mono (known_mono sv M r a)⟩

/-- Run the comparisons for all known columns. We may ask the extra
question for each bit in advance and use the relevant answer later. -/
theorem comparison_terms (hf : FO.DefSet F) (l : List Term) :
    ∃ qs : List Term, ∀ M : RowMatrix, ∀ r : M.B → ℕ, Function.Injective r →
      ∀ a b, Same l M r a b → Same qs M r a b →
      ∀ w : I → M.B, (∀ i, w i ∈ known l M r a) → ∀ c ∈ known l M r a,
        Compared M r a b (F M w) (known qs M r a) c := by
  obtain ⟨qs,all⟩ := gather [false,true] _ (comparisons_for_bit hf l)
  refine ⟨qs,?_⟩
  intro M r hr a b same st w hw c hc
  constructor
  · intro j
    obtain ⟨u,sub,h⟩ := all j (by cases j <;> simp)
    exact (h M r hr a b same (same_sub st (fun _ x => sub x)) w hw c hc).1.mono
      (known_mono (fun _ x => sub x) M r a)
  · intro j _ _
    obtain ⟨u,sub,h⟩ := all j (by cases j <;> simp)
    exact (h M r hr a b same (same_sub st (fun _ x => sub x)) w hw c hc).2.mono
      (known_mono (fun _ x => sub x) M r a)


/-- Compile a succession of rounds, keeping all earlier registers. Each
individual level is finite. We will use the list at a fixed final level. -/
theorem ladder (Step : ℕ → List Term → List Term → Prop)
    (h : ∀ i l, ∃ t, l ⊆ t ∧ Step i l t) (l : List Term) :
    ∃ L : ℕ → List Term, L 0 = l ∧
      (∀ i j, i ≤ j → L i ⊆ L j) ∧ ∀ i, Step i (L i) (L (i+1)) := by
  let L : ℕ → List Term := Nat.rec l (fun i s => Classical.choose (h i s))
  refine ⟨L, rfl, ?_, fun i => (Classical.choose_spec (h i (L i))).2⟩
  intro i j le
  induction le with
  | refl => exact fun _ hx => hx
  | @step j _ ih => exact ih.trans (Classical.choose_spec (h j (L j))).1

end Seese.Collision
