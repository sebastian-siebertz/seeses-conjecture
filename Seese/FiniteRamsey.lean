module

public import Seese.MatchingLiterature
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod

/-! Finite Ramsey in the form used for the matchings. In the induction
step we first make the color of a list depend only on its first entry.
An ordinary pigeonhole argument then finishes the proof. -/

@[expose] public section

namespace Seese
namespace FiniteRamsey

variable {D : Type} {n N s : ℕ}

/-- If each fiber is small, we can encode a point by its color together
with one of s indices. -/
theorem many [Fintype D] [DecidableEq D] (c : Fin N → D)
    (lt : Fintype.card D * s < N) :
    ∃ d, s ≤ (Finset.univ.filter (fun i => c i = d)).card := by
  let F := fun d => Finset.univ.filter (fun i => c i = d)
  by_contra! h
  have bound (d : D) : (F d).card ≤ s := (h d).le
  let g := fun d (x : F d) =>
    Fin.castLE (bound d) (((F d).orderIsoOfFin rfl).symm x)
  have collide (d e : D) (x : F d) (y : F e) : (d,g d x) = (e,g e y) → x.val = y.val := by
    intro eq
    have same := (Prod.mk.inj eq).1
    subst e
    have he := (Prod.mk.inj eq).2
    exact congrArg Subtype.val (((F d).orderIsoOfFin rfl).symm.injective
      (Fin.ext (congrArg (@Fin.val s) he)))
  let f := fun i : Fin N => (c i,g (c i) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
  have inj : Function.Injective f := fun _ _ he => collide _ _ _ _ he
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
  exact lt.not_ge size

theorem single [Finite D] (s : ℕ) :
    ∃ N : ℕ, ∀ c : Fin N → D, ∃ (u : Fin s → Fin N) (d : D),
      StrictMono u ∧ ∀ i, c (u i) = d := by
  classical
  let _ := Fintype.ofFinite D
  refine ⟨Fintype.card D * s + 1,?_⟩
  intro c
  obtain ⟨d,h⟩ := many c (Nat.lt_succ_self _)
  let F := Finset.univ.filter (fun i => c i = d)
  let u := F.orderEmbOfFin rfl
  have hu : StrictMono (Fin.castLE h) := fun _ _ hij => hij
  exact ⟨u ∘ Fin.castLE h,d,u.strictMono.comp hu,
    fun i => (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl _)).2⟩

/-- Prepend a point below all positions of an increasing list. -/
def start (u : Fin s → Fin N) : Fin (s+1) → Fin (N+1) :=
  prepend 0 (Fin.succ ∘ u)

theorem start_mono {u : Fin s → Fin N} (hu : StrictMono u) : StrictMono (start u) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [start,prepend] at h ⊢
  exact hu h

theorem below {e : Fin n → Fin (s+1)} (he : StrictMono e) (h : ∀ i, e i ≠ 0) :
    ∃ f : Fin n → Fin s, StrictMono f ∧ e = Fin.succ ∘ f := by
  exact ⟨fun i => (e i).pred (h i),fun _ _ lt => Fin.pred_lt_pred_iff.mpr (he lt),
    funext fun i => (Fin.succ_pred (e i) (h i)).symm⟩

/-- Either a sublist begins with zero or all its entries are positive. -/
theorem cases_start {e : Fin (n+1) → Fin (s+1)} (he : StrictMono e) :
    (∃ f : Fin n → Fin s, StrictMono f ∧ e = start f) ∨
    (∃ f : Fin (n+1) → Fin s, StrictMono f ∧ e = Fin.succ ∘ f) := by
  by_cases head : e 0 = 0
  · have nz (i : Fin n) : e i.succ ≠ 0 := by
      have h := he (Fin.succ_pos i)
      rw [head] at h
      exact h.ne'
    obtain ⟨f,hf,eq⟩ := below (he.comp Fin.strictMono_succ) nz
    refine Or.inl ⟨f,hf,?_⟩
    funext i
    cases i using Fin.cases with
    | zero => exact head
    | succ i =>
      simp only [start,prepend,Fin.cases_succ]
      exact congrFun eq i
  right
  apply below he
  intro i hi
  exact head (le_antisymm (hi ▸ he.monotone (Fin.zero_le i)) (Fin.zero_le _))

def Homogeneous (D : Type) (n s : ℕ) :=
  ∃ N : ℕ, ∀ color : (Fin n → Fin N) → D,
    ∃ (u : Fin s → Fin N) (d : D), StrictMono u ∧
      ∀ e : Fin n → Fin s, StrictMono e → color (u ∘ e) = d

/-- Sieve the tail by the induction hypothesis after fixing the least
point. Then apply the previous construction to that tail. -/
theorem first_only (ih : ∀ s, Homogeneous D n s) (s : ℕ) :
    ∃ N : ℕ, ∀ color : (Fin (n+1) → Fin N) → D,
      ∃ (u : Fin s → Fin N) (c : Fin s → D), StrictMono u ∧
        ∀ e : Fin (n+1) → Fin s, StrictMono e → color (u ∘ e) = c (e 0) := by
  induction s with
  | zero =>
    exact ⟨0,fun _ => ⟨id,Fin.elim0,strictMono_id,fun e _ => Fin.elim0 (e 0)⟩⟩
  | succ s previous =>
    obtain ⟨M,thin⟩ := previous
    obtain ⟨N,tail⟩ := ih M
    refine ⟨N+1,?_⟩
    intro color
    obtain ⟨u,d,hu,head⟩ := tail (fun e => color (start e))
    obtain ⟨v,c,hv,rest⟩ := thin (fun e => color (Fin.succ ∘ u ∘ e))
    refine ⟨start (u ∘ v),prepend d c,start_mono (hu.comp hv),?_⟩
    intro e he
    rcases cases_start he with ⟨f,hf,rfl⟩ | ⟨f,hf,rfl⟩
    · have eq : start (u ∘ v) ∘ start f = start (u ∘ v ∘ f) := by
        funext i
        cases i using Fin.cases <;> simp [start,prepend]
      rw [eq]
      exact head (v ∘ f) (hv.comp hf)
    have eq : start (u ∘ v) ∘ Fin.succ ∘ f = Fin.succ ∘ u ∘ v ∘ f := by
      funext i
      simp [start,prepend]
    rw [eq]
    simpa [prepend] using rest f hf

theorem homogeneous [Finite D] (n s : ℕ) : Homogeneous D n s := by
  induction n generalizing s with
  | zero =>
    refine ⟨s,fun color => ⟨id,color Fin.elim0,strictMono_id,?_⟩⟩
    exact fun _ _ => congrArg color (Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨s',one⟩ := single (D := D) s
    obtain ⟨N,first⟩ := first_only ih s'
    refine ⟨N,?_⟩
    intro color
    obtain ⟨u,c,hu,h⟩ := first color
    obtain ⟨v,d,hv,mono⟩ := one c
    exact ⟨u ∘ v,d,hu.comp hv,fun e he =>
      (h (v ∘ e) (hv.comp he)).trans (mono (e 0))⟩

end FiniteRamsey

theorem provedRamsey : Literature.Ramsey :=
  ⟨fun _ _ _ n s => FiniteRamsey.homogeneous n s⟩

end Seese
