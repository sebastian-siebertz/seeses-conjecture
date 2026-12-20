module

public import Seese.MatchingLiterature
public import Mathlib.Data.Fintype.Prod

/-! Erdős-Szekeres by assigning two lengths to each point. Comparable
points cannot receive the same pair of lengths. -/

@[expose] public section

namespace Seese
namespace MonotoneLists

variable {m N n : ℕ} {f : Fin N → Fin m}

/-- There is a strictly increasing subsequence with t+1 entries starting
at the position i. -/
def Run (f : Fin N → Fin m) (i : Fin N) (t : ℕ) :=
  ∃ e : Fin (t+1) → Fin N, e 0 = i ∧ StrictMono e ∧ StrictMono (f ∘ e)

theorem one (f : Fin N → Fin m) (i : Fin N) : Run f i 0 := by
  refine ⟨fun _ => i,rfl,?_,?_⟩ <;> intro a b h <;> omega

theorem before {a : Fin m} {u : Fin (n+1) → Fin m} (hu : StrictMono u) (ha : a < u 0) :
    StrictMono (prepend a u) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prepend] at h ⊢
  · exact lt_of_lt_of_le ha (hu.monotone (Fin.zero_le _))
  exact hu h

theorem extend {i j : Fin N} (h : i < j) (rise : f i < f j) (run : Run f j n) :
    Run f i (n+1) := by
  obtain ⟨e,rfl,he,he'⟩ := run
  have eq : f ∘ prepend i e = prepend (f i) (f ∘ e) := by
    funext a
    cases a using Fin.cases <;> simp [prepend]
  exact ⟨prepend i e,rfl,before he h,eq.symm ▸ before he' rise⟩

/-- If no subsequence of length n+1 starts here, there is some last
length below it at which extension fails. -/
theorem level {i : Fin N} (h : ¬ Run f i n) :
    ∃ r : Fin n, Run f i r.val ∧ ¬ Run f i (r.val+1) := by
  induction n with
  | zero => exact (h (one f i)).elim
  | succ n ih =>
    by_cases run : Run f i n
    · exact ⟨Fin.last n,run,h⟩
    obtain ⟨r,hr⟩ := ih run
    exact ⟨r.castSucc,hr⟩

theorem label (h : ∀ i, ¬ Run f i n) :
    ∃ r : Fin N → Fin n, ∀ i j, i < j → f i < f j → r i ≠ r j := by
  choose r hr using fun i => level (h i)
  refine ⟨r,?_⟩
  intro i j lt rise eq
  have run := extend lt rise (hr j).1
  rw [← eq] at run
  exact (hr i).2 run

end MonotoneLists

open MonotoneLists in
theorem provedErdosSzekeres : Literature.ErdosSzekeres := by
  constructor
  intro n m f hf
  cases n with
  | zero =>
    exact ⟨Fin.elim0,fun {i} => Fin.elim0 i,Or.inl (fun {i} => Fin.elim0 i)⟩
  | succ n =>
    let g := Fin.rev ∘ f
    by_cases rise : ∃ i, Run f i n
    · obtain ⟨_,e,_,he,h⟩ := rise
      exact ⟨e,he,Or.inl h⟩
    by_cases fall : ∃ i, Run g i n
    · obtain ⟨_,e,_,he,h⟩ := fall
      exact ⟨e,he,Or.inr (fun _ _ lt => Fin.rev_lt_rev.mp (h lt))⟩
    obtain ⟨a,ha⟩ := label (not_exists.mp rise)
    obtain ⟨b,hb⟩ := label (not_exists.mp fall)
    let pair := fun i => (a i,b i)
    have distinct (i j) (h : i < j) : pair i ≠ pair j := by
      intro eq
      rcases lt_or_gt_of_ne (hf.ne h.ne) with up | down
      · exact ha i j h up (Prod.mk.inj eq).1
      exact hb i j h (Fin.rev_lt_rev.mpr down) (Prod.mk.inj eq).2
    have inj : Function.Injective pair := by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun h => distinct _ _ h eq.symm)
        (le_of_not_gt fun h => distinct _ _ h eq)
    have size := Fintype.card_le_of_injective pair inj
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
    exact ((Nat.mul_self_lt_mul_self (Nat.lt_succ_self n)).not_ge size).elim

end Seese
