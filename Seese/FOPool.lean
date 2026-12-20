module

public import Seese.FODivision
public import Seese.Terms

/-! A list of terms bounds the arity of all the tests for minimizers at a
    given stage. A list of templates covers every possible pool, even when
    different searches restrict their pools by different sets of rows. -/

@[expose] public section

namespace Seese.Collision

open FO

/-- A test for a rival. The parameter in the first position is the target. -/
structure Template where
  arity : ℕ
  D : ∀ M : RowMatrix, M.B → (Fin arity → M.B) → M.B → Prop
  fo : DefTest (fun M (v : Option (Fin arity) → M.B) => D M (v none) (v ∘ some))

/-- The region and the current pool use the same list of parameter slots.
    The region does not mention the target. -/
structure PoolCode where
  arity : ℕ
  F : ∀ M : RowMatrix, (Fin arity → M.B) → Set M.B
  P : ∀ M : RowMatrix, M.B → (Fin arity → M.B) → Set M.B
  region : DefSet F
  pool : DefSet (fun M (v : Option (Fin arity) → M.B) => P M (v none) (v ∘ some))

namespace PoolCode

variable {n m : ℕ}

def toTemplate (p : PoolCode) : Template where
  arity := p.arity
  D := fun M a u => Minimizer M (p.F M u) a (p.P M a u)
  fo := minimizer_fo (p.region.reindex some) none p.pool

def initial {F : ∀ M : RowMatrix, (Fin n → M.B) → Set M.B} (hf : DefSet F) : PoolCode where
  arity := n
  F := F
  P := fun M a u => Rivals M (F M u) a
  region := hf
  pool := rivals_fo (hf.reindex some) none

/-- Extend the pool parameters by m rows, possibly none. -/
def rows (p : PoolCode) (m : ℕ) : PoolCode where
  arity := p.arity + m
  F := fun M u => p.F M (u ∘ Fin.castAdd m)
  P := fun M a u => ByRows M a (p.P M a (u ∘ Fin.castAdd m))
    (Set.range (u ∘ Fin.natAdd p.arity))
  region := p.region.reindex (Fin.castAdd m)
  pool := by
    let _ : Finite (Fin m) := .intro (Equiv.refl _)
    have hS : DefSet (fun (M : RowMatrix) (v : Option (Fin (p.arity + m)) → M.B) =>
        Set.range (v ∘ some ∘ Fin.natAdd p.arity)) :=
      Definable.finite_ex (J := Fin m)
        (fun i => Definable.eq (some (some (Fin.natAdd p.arity i))) none)
    exact byRows_fo (p.pool.reindex (Option.map (Fin.castAdd m))) hS none

/-- Extend by the three known entries c,d,y in the second kind of restriction. -/
def col (p : PoolCode) (j : Bool) : PoolCode where
  arity := p.arity + 3
  F := fun M u => p.F M (u ∘ Fin.castAdd 3)
  P := fun M a u => ByColumn M (p.F M (u ∘ Fin.castAdd 3)) a (p.P M a (u ∘ Fin.castAdd 3))
    (u (Fin.natAdd p.arity (0 : Fin 3))) j (u (Fin.natAdd p.arity (1 : Fin 3)))
    (u (Fin.natAdd p.arity (2 : Fin 3)))
  region := p.region.reindex (Fin.castAdd 3)
  pool := byColumn_fo (p.region.reindex (some ∘ Fin.castAdd 3))
    (p.pool.reindex (Option.map (Fin.castAdd 3))) none
    (some (Fin.natAdd p.arity (0 : Fin 3))) j (some (Fin.natAdd p.arity (1 : Fin 3)))
    (some (Fin.natAdd p.arity (2 : Fin 3)))

def expand (k : ℕ) (p : PoolCode) : List PoolCode :=
  p.col false :: p.col true :: (List.range (k+1)).map p.rows

def stages (start : PoolCode) (k : ℕ) : ℕ → List PoolCode
  | 0 => [start]
  | i+1 => (stages start k i).flatMap (expand k)

variable {M : RowMatrix} {r : M.B → ℕ} {a : M.B} {l : List Term}

/-- Every subset of the known rows can be listed with at most l.length slots. -/
private theorem known_range {S : Set M.B} (hs : S ⊆ Term.known l M r a) :
    ∃ (m : ℕ) (u : Fin m → M.B), m ≤ l.length ∧ Set.range u = S := by
  classical
  let f := fun q : Term => (q.get M r a).filter (fun x => decide (x ∈ S))
  let t := l.filterMap f
  refine ⟨t.length, t.get, List.length_filterMap_le _ _, ?_⟩
  apply Set.ext
  intro x
  rw [Set.mem_range, ← List.mem_iff_get]
  simp only [t, List.mem_filterMap, f, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, _, hx⟩
    exact hx
  · intro hx
    obtain ⟨q, hq, he⟩ := hs hx
    exact ⟨q, hq, he, hx⟩

private def append (u : Fin n → M.B) (v : Fin m → M.B) : Fin (n + m) → M.B :=
  Fin.addCases (motive := fun _ => M.B) u v

private theorem append_known {S : Set M.B} {u : Fin n → M.B} {v : Fin m → M.B}
    (hu : ∀ i, u i ∈ S) (hv : ∀ i, v i ∈ S) : ∀ i, append (M := M) u v i ∈ S := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa [append] using hu i
  | right i => simpa [append] using hv i

private theorem append_left (u : Fin n → M.B) (v : Fin m → M.B) :
    append (M := M) u v ∘ Fin.castAdd m = u := by
  funext i
  simp [append]

private theorem append_right (u : Fin n → M.B) (v : Fin m → M.B) :
    append (M := M) u v ∘ Fin.natAdd n = v := by
  funext i
  simp [append]

/-- At step i, each possible pool has a description in the fixed list at step i.
    The tuple includes the parameters for the region, as well as the ones used
    to narrow the pool. -/
theorem covers {F P : Set M.B} {A : ℕ → Set M.B} {i : ℕ} (h : Pool M F a A i P)
    (start : PoolCode) (u : Fin start.arity → M.B)
    (hu : ∀ j, u j ∈ Term.known l M r a) (hf : start.F M u = F)
    (hp : start.P M a u = Rivals M F a)
    (ha : ∀ j ≤ i, A j ⊆ Term.known l M r a) :
    ∃ p ∈ stages start l.length i, ∃ v : Fin p.arity → M.B,
      (∀ j, v j ∈ Term.known l M r a) ∧ p.F M v = F ∧ p.P M a v = P := by
  induction h with
  | start => exact ⟨start, List.mem_cons_self, u, hu, hf, hp⟩
  | @rows i P S _ hs ih =>
    obtain ⟨p, mem, v, hv, hF, hP⟩ := ih (fun j hj => ha j (Nat.le_succ_of_le hj))
    have known : S ⊆ Term.known l M r a := hs.trans (ha _ (Nat.le_refl _))
    obtain ⟨m, w, hm, hw⟩ := known_range known
    have hw' (j : Fin m) : w j ∈ Term.known l M r a := by
      apply known
      rw [← hw]
      exact ⟨j, rfl⟩
    have mem' : p.rows m ∈ expand l.length p := by
      exact .tail _ (.tail _ (List.mem_map.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩))
    refine ⟨p.rows m, List.mem_flatMap.mpr ⟨p, mem, mem'⟩, append (M := M) v w,
      append_known (M := M) hv hw', ?_, ?_⟩
    · simp [rows, append_left, hF]
    · simp [rows, append_left, append_right, hP, hw]
  | @col i P c d y j _ hc hd hy ih =>
    obtain ⟨p, mem, v, hv, hF, hP⟩ := ih (fun j hj => ha j (Nat.le_succ_of_le hj))
    let w : Fin 3 → M.B := prepend c (prepend d (prepend y Fin.elim0))
    have hw' (j : Fin 3) : w j ∈ Term.known l M r a := by
      apply ha (i+1) (Nat.le_refl _)
      cases j using Fin.cases with
      | zero => exact hc
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hd
        | succ j =>
          cases j using Fin.cases with
          | zero => exact hy
          | succ j => exact j.elim0
    have mem' : p.col j ∈ expand l.length p := by
      cases j <;> simp [expand]
    refine ⟨p.col j, List.mem_flatMap.mpr ⟨p, mem, mem'⟩, append (M := M) v w,
      append_known (M := M) hv hw', ?_, ?_⟩
    · simp [col, append_left, hF]
    · simp only [col, append_left, hP, hF]
      simp only [append, Fin.addCases_right]
      rfl

end PoolCode

/-- Choose all templates before the input matrix. The bound at round i
    only depends on the known terms available by that round. -/
theorem pool_templates {I : Type} [Finite I] {F : ∀ M : RowMatrix, (I → M.B) → Set M.B}
    (hf : DefSet F) (l : List Term) (i : ℕ) :
    ∃ templates : List Template,
      ∀ (M : RowMatrix) (r : M.B → ℕ) (a : M.B) (u : I → M.B),
      (∀ j, u j ∈ Term.known l M r a) →
      ∀ A : ℕ → Set M.B, (∀ j ≤ i, A j ⊆ Term.known l M r a) →
      ∀ P, Pool M (F M u) a A i P →
        ∃ t ∈ templates, ∃ v : Fin t.arity → M.B,
          (∀ j, v j ∈ Term.known l M r a) ∧
          ∀ z, Minimizer M (F M u) a P z ↔ t.D M a v z := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  let start := PoolCode.initial (hf.reindex e)
  refine ⟨(PoolCode.stages start l.length i).map PoolCode.toTemplate, ?_⟩
  intro M r a u hu A ha P hp
  have eq : start.F M (u ∘ e.symm) = F M u := by
    change F M ((u ∘ e.symm) ∘ e) = F M u
    congr 1
    funext j
    simp
  obtain ⟨p, mem, v, hv, hF, hP⟩ := PoolCode.covers hp start (u ∘ e.symm)
    (fun j => hu _) eq (congrArg (fun H => Rivals M H a) eq) ha
  refine ⟨p.toTemplate, List.mem_map.mpr ⟨p, mem, rfl⟩, v, hv, ?_⟩
  intro z
  change _ ↔ Minimizer M (p.F M v) a (p.P M a v) z
  rw [hF, hP]

end Seese.Collision
