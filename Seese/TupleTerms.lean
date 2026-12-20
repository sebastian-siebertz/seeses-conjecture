module

public import Seese.Terms
public import Seese.FOCalculus
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option

/-! The tuple construction at the end of Section 7. A tuple is recovered
one coordinate at a time, requiring that the prefix still have a completion. -/

@[expose] public section

namespace Seese

namespace Term

variable {I : Type} {n : ℕ}

private def argsList (l : List Term) : (n : ℕ) → List (Fin n → Term)
  | 0 => [Fin.elim0]
  | n+1 => l.flatMap fun q => (argsList l n).map (fun v => prepend q v)

private theorem argsList_mem (l : List Term) (f : Fin n → Term)
    (hf : ∀ i, f i ∈ l) : f ∈ argsList l n := by
  induction n with
  | zero =>
    rw [argsList, List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [argsList, List.mem_flatMap]
    refine ⟨f 0,hf 0,List.mem_map.mpr ⟨fun i => f i.succ,ih _ (fun i => hf _),?_⟩⟩
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ j => simp [prepend]

/-- Every FO test gives a finite list of term questions, for all ways of
instantiating its parameters from the previously known vertices. -/
theorem collect_query [Finite I]
    {R : ∀ M : RowMatrix, (Option I → M.B) → M.B → Prop}
    (h : FO.DefTest R) (early : Bool) (l : List Term) :
    ∃ l' : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (w : I → M.B),
      (∀ i, w i ∈ known l M r a) →
      ∀ z, Starts r {y | R M (bindOne (if early then a else y) w) y ∧
        (early = true → r y < r a)} z → z ∈ known l' M r a := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let f : Option (Option I) → Fin (n+2) :=
    bindOne 0 (bindOne (Fin.succ 0) (fun i => (e i).succ.succ))
  obtain ⟨φ,hφ⟩ := h (n+2) f
  refine ⟨(argsList l n).map (Term.ask early φ),?_⟩
  intro M r a w hw z hz
  let q := fun i => Classical.choose (hw (e.symm i))
  have spec := fun i => Classical.choose_spec (hw (e.symm i))
  have hq : ∀ i, (q i).get M r a = some ((w ∘ e.symm) i) := fun i => (spec i).2
  refine ⟨Term.ask early φ q,List.mem_map.mpr
    ⟨q,argsList_mem _ _ (fun i => (spec i).1),rfl⟩,?_⟩
  rw [get_some_iff hq]
  have hs : ∀ y t, φ.test M (prepend t (w ∘ e.symm)) y ↔ R M (bindOne t w) y := by
    intro y t
    rw [FO.test,hφ]
    have eq : (prepend y (prepend t (w ∘ e.symm)) ∘ f) ∘ some = bindOne t w := by
      funext i
      cases i with
      | none => rfl
      | some i => simp [prepend,f,bindOne]
    change R M ((prepend y (prepend t (w ∘ e.symm)) ∘ f) ∘ some) y ↔ _
    rw [eq]
  simp only [hs]
  exact hz

/-- An unrestricted question may not use the target. -/
theorem collect_first [Finite I] {R : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}
    (h : FO.DefTest R) (l : List Term) :
    ∃ l' : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (w : I → M.B), (∀ i, w i ∈ known l M r a) →
      (∃ z, R M w z) → ∃ z ∈ known l' M r a, R M w z := by
  have hd : FO.DefTest (fun M (u : Option I → M.B) z => R M (u ∘ some) z) :=
    h.apply (some ∘ some) none
  obtain ⟨l',hl⟩ := collect_query hd false l
  refine ⟨l',?_⟩
  intro M r hr a w hw existsR
  obtain ⟨z,hz⟩ := exists_starts hr (A := {z | R M w z}) existsR
  refine ⟨z,hl M r a w hw z ?_,hz.1⟩
  simpa [bindOne,Function.comp_def] using hz

end Term

namespace FO.Definable

variable {I J : Type} {n : ℕ}

private def takeHead : I ⊕ Fin (n+1) → Option I ⊕ Fin n :=
  Sum.elim (fun i => .inl (some i)) (Fin.cases (.inl none) Sum.inr)

private theorem head_subst {B : Type} (x : B) (v : I → B) (w : Fin n → B) :
    Sum.elim (bindOne x v) w ∘ takeHead = Sum.elim v (prepend x w) := by
  funext j
  cases j with
  | inl i => rfl
  | inr i =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp [takeHead,prepend]

private theorem splitHead {B : Type} (w : Fin (n+1) → B) :
    prepend (w 0) (fun j => w j.succ) = w := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [prepend]

/-- An existential block of fixed length is a first-order quantifier block. -/
theorem exists_fin {P : ∀ M : RowMatrix, (I ⊕ Fin n → M.B) → Prop} (hp : FO.Definable P) :
    FO.Definable (fun M (v : I → M.B) => ∃ w, P M (Sum.elim v w)) := by
  induction n generalizing I with
  | zero =>
    apply (hp.reindex (Sum.elim id Fin.elim0)).congr
    intro M v
    have eq : ∀ w : Fin 0 → M.B,
        v ∘ Sum.elim id Fin.elim0 = Sum.elim v w := by
      intro w
      funext i
      cases i with
      | inl => rfl
      | inr j => exact Fin.elim0 j
    exact ⟨fun h => ⟨Fin.elim0,eq _ ▸ h⟩,fun ⟨w, hw⟩ => (eq w).symm ▸ hw⟩
  | succ n ih =>
    apply (ih (hp.reindex takeHead)).ex.congr
    intro M v
    simp only [head_subst]
    constructor
    · rintro ⟨x,w,hw⟩
      exact ⟨prepend x w,hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨w 0,fun j => w j.succ,by rw [splitHead]; exact hw⟩

open Term

/-- Given any tuple satisfying a first-order condition, we can find some
tuple satisfying that condition by first-kind questions. -/
theorem collect_fin [Finite I] {P : ∀ M : RowMatrix, (I ⊕ Fin n → M.B) → Prop}
    (hp : FO.Definable P) (l : List Term) :
    ∃ l' : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (v : I → M.B), (∀ i, v i ∈ known l M r a) →
      (∃ w, P M (Sum.elim v w)) →
      ∃ w, P M (Sum.elim v w) ∧ ∀ j, w j ∈ known l' M r a := by
  induction n generalizing I l with
  | zero =>
    refine ⟨[],?_⟩
    rintro M r hr a v hv ⟨w,hw⟩
    exact ⟨w,hw,fun j => Fin.elim0 j⟩
  | succ n ih =>
    have head : FO.DefTest (fun M (v : I → M.B) x => ∃ w, P M (Sum.elim v (prepend x w))) := by
      apply (exists_fin (hp.reindex takeHead)).congr
      intro M u
      have eq : u = bindOne (u none) (u ∘ some) := by
        funext i
        cases i <;> rfl
      apply exists_congr
      intro w
      rw [eq, head_subst]
      rfl
    obtain ⟨l₁,h₁⟩ := collect_first head l
    obtain ⟨l₂,h₂⟩ := ih (hp.reindex takeHead) (l ++ l₁)
    refine ⟨l₁ ++ l₂,?_⟩
    rintro M r hr a v hv ⟨w,hw⟩
    obtain ⟨x,hx,w',hw'⟩ := h₁ M r hr a v hv
      ⟨w 0,fun j => w j.succ,by rw [splitHead]; exact hw⟩
    have hk : ∀ i, bindOne x v i ∈ known (l ++ l₁) M r a := by
      intro i
      cases i with
      | none => exact known_mono (fun _ h => List.mem_append.mpr (Or.inr h)) M r a hx
      | some i => exact known_mono (fun _ h => List.mem_append.mpr (Or.inl h)) M r a (hv i)
    obtain ⟨w'',hw'',hk''⟩ := h₂ M r hr a (bindOne x v) hk ⟨w',by rw [head_subst]; exact hw'⟩
    rw [head_subst] at hw''
    refine ⟨prepend x w'',hw'',?_⟩
    intro j
    induction j using Fin.cases with
    | zero => exact known_mono (fun _ h => List.mem_append.mpr (Or.inl h)) M r a hx
    | succ j =>
      simpa [prepend] using known_mono (l' := l₁ ++ l₂) (fun _ h => List.mem_append.mpr (Or.inr h))
        M r a (hk'' j)

theorem collect_tuple [Finite I] [Finite J] {P : ∀ M : RowMatrix, (I ⊕ J → M.B) → Prop}
    (hp : FO.Definable P) (l : List Term) :
    ∃ l' : List Term, ∀ (M : RowMatrix) (r : M.B → ℕ), Function.Injective r →
      ∀ (a : M.B) (v : I → M.B), (∀ i, v i ∈ known l M r a) →
      (∃ w, P M (Sum.elim v w)) →
      ∃ w, P M (Sum.elim v w) ∧ ∀ j, w j ∈ known l' M r a := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨l',h⟩ := (hp.reindex (Sum.map id e)).collect_fin l
  refine ⟨l',?_⟩
  rintro M r hr a v hv ⟨w,hw⟩
  have eq (w' : Fin n → M.B) :
      Sum.elim v w' ∘ Sum.map id e = Sum.elim v (w' ∘ e) := by
    funext j
    cases j <;> rfl
  have back : (w ∘ e.symm) ∘ e = w := by
    funext j
    simp
  obtain ⟨w',hw',hk⟩ := h M r hr a v hv ⟨w ∘ e.symm, by rw [eq,back]; exact hw⟩
  rw [eq] at hw'
  exact ⟨w' ∘ e,hw',fun j => hk (e j)⟩

end FO.Definable

end Seese
