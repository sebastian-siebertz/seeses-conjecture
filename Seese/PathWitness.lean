module

public import Seese.Graph

/-! A path certificate for finiteness, also on infinite ambient graphs. -/

@[expose] public section

namespace Seese

variable {B : Type}

def OneIn (E : B → B → Prop) (P : Set B) (x : B) : Prop :=
  ∃ y ∈ P, E x y ∧ ∀ z ∈ P, E x z → z = y

def TwoIn (E : B → B → Prop) (P : Set B) (x : B) : Prop :=
  ∃ y ∈ P, ∃ z ∈ P, y ≠ z ∧ E x y ∧ E x z ∧ ∀ w ∈ P, E x w → w = y ∨ w = z

def Cert (E : B → B → Prop) (D P : Set B) : Prop :=
  (∀ x ∈ D, x ∉ P) ∧
  (∀ S : Set B, ∀ x ∈ P, x ∈ S →
    (∀ y ∈ P, y ∈ S → ∀ z ∈ P, E y z → z ∈ S) → ∀ y ∈ P, y ∈ S) ∧
  (∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ OneIn E P a ∧ OneIn E P b ∧
    ∀ x ∈ P, x ≠ a → x ≠ b → TwoIn E P x) ∧
  (∀ x ∈ D, OneIn E P x) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ P, E x z → E y z → x = y)


namespace PathWitness

variable {E : B → B → Prop} {P S : Set B} {a b x y : B}

/-- Record the visited vertices and the current endpoint of a finite simple path. -/
inductive Visit (E : B → B → Prop) (P : Set B) (a : B) : Set B → B → Prop
  | start : a ∈ P → Visit E P a {a} a
  | step {S : Set B} {x y : B} :
      Visit E P a S x → y ∈ P → E x y → y ∉ S → Visit E P a (insert y S) y

theorem Visit.info (v : Visit E P a S x) :
    S.Finite ∧ S ⊆ P ∧ x ∈ S ∧ ∀ y ∈ S, ∃ U, Visit E P a U y := by
  induction v with
  | start pa =>
    refine ⟨Set.finite_singleton a, Set.singleton_subset_iff.mpr pa, rfl, ?_⟩
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨_, .start pa⟩
  | step prev py e fresh ih =>
    refine ⟨ih.1.insert _, Set.insert_subset py ih.2.1, Set.mem_insert _ _, ?_⟩
    rintro z (rfl | hz)
    · exact ⟨_, .step prev py e fresh⟩
    exact ih.2.2.2 z hz

theorem Visit.previous (v : Visit E P a S x) (ne : x ≠ a) :
    ∃ z ∈ S, E z x := by
  cases v with
  | start => exact (ne rfl).elim
  | step prev _ e _ => exact ⟨_, Set.mem_insert_of_mem _ prev.info.2.2.1, e⟩

private theorem only_one (one : OneIn E P x) {u v : B}
    (hu : u ∈ P) (hv : v ∈ P) (eu : E x u) (ev : E x v) : u = v := by
  obtain ⟨_, _, _, only⟩ := one
  exact (only u hu eu).trans (only v hv ev).symm

private theorem only_two (two : TwoIn E P x) {u v w : B}
    (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P)
    (eu : E x u) (ev : E x v) (ew : E x w) (ne : u ≠ v) : w = u ∨ w = v := by
  obtain ⟨a, _, b, _, _, _, _, only⟩ := two
  rcases only _ hu eu with rfl | rfl <;> rcases only _ hv ev with h | h
  · exact (ne h.symm).elim
  · rw [h]; exact only _ hw ew
  · rw [h]; exact (only _ hw ew).symm
  exact (ne h.symm).elim

/-- After leaving a vertex, all its neighbors in P have already been visited. -/
theorem Visit.closed_except (v : Visit E P a S x) (sym : ∀ {i j}, E i j → E j i)
    (degree : ∀ z ∈ P, OneIn E P z ∨ TwoIn E P z) (one : OneIn E P a) :
    ∀ z ∈ S, z ≠ x → ∀ w ∈ P, E z w → w ∈ S := by
  induction v with
  | start =>
    intro z hz ne
    exact (ne (Set.mem_singleton_iff.mp hz)).elim
  | @step U u y prev py edge fresh ih =>
    rintro z (rfl | hz) ne w pw zw
    · exact (ne rfl).elim
    by_cases zu : z = u
    · subst z
      by_cases ua : u = a
      · exact .inl (only_one (ua.symm ▸ one) pw py zw edge)
      obtain ⟨p, hp, ep⟩ := prev.previous ua
      rcases degree u (prev.info.2.1 hz) with single | two
      · exact .inl (only_one single pw py zw edge)
      have np : y ≠ p := fun e => fresh (e.symm ▸ hp)
      exact (only_two two py (prev.info.2.1 hp) pw edge (sym ep) zw np).imp id
        (fun (e : w = p) => e.symm ▸ hp)
    exact .inr (ih z hz zu w pw zw)

theorem path_finite (sym : ∀ {i j}, E i j → E j i)
    (conn : ∀ S : Set B, ∀ x ∈ P, x ∈ S →
      (∀ y ∈ P, y ∈ S → ∀ z ∈ P, E y z → z ∈ S) → ∀ y ∈ P, y ∈ S)
    (pa : a ∈ P) (pb : b ∈ P) (ne : a ≠ b) (oa : OneIn E P a) (ob : OneIn E P b)
    (two : ∀ z ∈ P, z ≠ a → z ≠ b → TwoIn E P z) : P.Finite := by
  let reached := {x | ∃ S, Visit E P a S x}
  have closed : ∀ y ∈ P, y ∈ reached → ∀ z ∈ P, E y z → z ∈ reached := by
    rintro y _ ⟨S, v⟩ z pz e
    by_cases sz : z ∈ S
    · exact v.info.2.2.2 z sz
    exact ⟨_, .step v pz e sz⟩
  obtain ⟨S, v⟩ := conn reached a pa ⟨_, .start pa⟩ closed b pb
  obtain ⟨z, sz, zb⟩ := v.previous ne.symm
  have degree : ∀ x ∈ P, OneIn E P x ∨ TwoIn E P x := by
    intro x px
    by_cases xa : x = a
    · exact .inl (xa.symm ▸ oa)
    by_cases xb : x = b
    · exact .inl (xb.symm ▸ ob)
    exact .inr (two x px xa xb)
  have covers : P ⊆ S := by
    have inS := v.info.2.2.1
    have cl : ∀ x ∈ P, x ∈ S → ∀ y ∈ P, E x y → y ∈ S := by
      intro x _ sx y py edge
      by_cases xb : x = b
      · subst x
        exact (only_one ob py (v.info.2.1 sz) edge (sym zb)).symm ▸ sz
      exact v.closed_except sym degree oa x sx xb y py edge
    exact fun x hx => conn S b pb inS cl x hx
  exact v.info.1.subset covers

end PathWitness

/-- No cardinality assumption on B. In particular P cannot have an additional
    infinite component since the connectivity test uses all subsets of B. -/
theorem Cert.finite {E : B → B → Prop} {D P : Set B} (h : Cert E D P)
    (sym : ∀ {x y}, E x y → E y x) (_irr : ∀ x, ¬ E x x) : D.Finite := by
  obtain ⟨_, conn, ⟨a, pa, b, pb, ne, oa, ob, two⟩, one, inj⟩ := h
  have pf := PathWitness.path_finite sym conn pa pb ne oa ob two
  have pick : ∀ x : D, ∃ y : P, E x.val y.val := by
    intro x
    obtain ⟨y, py, e, _⟩ := one x x.property
    exact ⟨⟨y, py⟩, e⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pick
  have fi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (inj x x.property y y.property _ (f y).property
      (by rw [← he]; exact hf x) (hf y))
  let _ := Set.finite_coe_iff.mpr pf
  exact Set.finite_coe_iff.mp (Finite.of_injective f fi)


namespace PathWitness

variable {n : ℕ}

abbrev SumPath (H : Graph) (n : ℕ) := H.B ⊕ Fin (n+2)

def edge (H : Graph) (f : H.B → Fin (n+2)) : SumPath H n → SumPath H n → Prop
  | .inl x, .inl y => H.E x y
  | .inl x, .inr j => f x = j
  | .inr j, .inl x => f x = j
  | .inr i, .inr j => i.val + 1 = j.val ∨ j.val + 1 = i.val

def graph (H : Graph) (f : H.B → Fin (n+2)) : Graph where
  B := SumPath H n
  finiteVertices := inferInstance
  E := edge H f
  symm := by
    intro x y h
    cases x <;> cases y
    · exact H.symm h
    · exact h
    · exact h
    exact Or.symm h
  loopless := by
    rintro (x | i)
    · exact H.loopless x
    simp [edge]

abbrev data (H : Graph) (n : ℕ) : Set (SumPath H n) := Set.range Sum.inl
abbrev path (H : Graph) (n : ℕ) : Set (SumPath H n) := Set.range Sum.inr

variable (H : Graph) (f : H.B → Fin (n+2))

private theorem walk (S : Set (SumPath H n))
    (cl : ∀ y ∈ path H n, y ∈ S → ∀ z ∈ path H n, edge H f y z → z ∈ S)
    (i j : Fin (n+2)) (hi : Sum.inr i ∈ S) : Sum.inr j ∈ S := by
  have ascend (l : ℕ) (hl : l < n+2) (le : i.val ≤ l) :
      Sum.inr (⟨l, hl⟩ : Fin (n+2)) ∈ S := by
    induction l, le using Nat.le_induction with
    | base => exact hi
    | succ k le ih =>
      have hk : k < n+2 := Nat.lt_of_succ_lt hl
      exact cl _ (Set.mem_range_self (⟨k, hk⟩ : Fin (n+2))) (ih hk) _
        (Set.mem_range_self _) (Or.inl rfl)
  have descend (l : ℕ) (hl : l < n+2) (le : j.val ≤ l) :
      Sum.inr (⟨l, hl⟩ : Fin (n+2)) ∈ S → Sum.inr j ∈ S := by
    induction l, le using Nat.le_induction with
    | base => exact id
    | succ k le ih =>
      intro h
      have hk : k < n+2 := Nat.lt_of_succ_lt hl
      exact ih hk (cl _ (Set.mem_range_self (⟨k+1, hl⟩ : Fin (n+2))) h _
        (Set.mem_range_self _) (Or.inr rfl))
  rcases Nat.le_total i.val j.val with le | le
  · exact ascend _ j.isLt le
  exact descend _ i.isLt le hi

private theorem degrees :
    ∃ a ∈ path H n, ∃ b ∈ path H n, a ≠ b ∧ OneIn (edge H f) (path H n) a ∧
      OneIn (edge H f) (path H n) b ∧
      ∀ x ∈ path H n, x ≠ a → x ≠ b → TwoIn (edge H f) (path H n) x := by
  let a : Fin (n+2) := ⟨0, by omega⟩
  let b : Fin (n+2) := ⟨n+1, by omega⟩
  refine ⟨_, Set.mem_range_self a, _, Set.mem_range_self b, ?_, ?_, ?_, ?_⟩
  · intro eq
    have := congrArg Fin.val (Sum.inr.inj eq)
    dsimp [a, b] at this
    omega
  · let j : Fin (n+2) := ⟨1, by omega⟩
    refine ⟨_, Set.mem_range_self j, .inl rfl, ?_⟩
    rintro _ ⟨l, rfl⟩ h
    apply congrArg Sum.inr
    apply Fin.ext
    change l.val = 1
    change 0+1 = l.val ∨ l.val+1 = 0 at h
    omega
  · let j : Fin (n+2) := ⟨n, by omega⟩
    refine ⟨_, Set.mem_range_self j, .inr rfl, ?_⟩
    rintro _ ⟨l, rfl⟩ h
    apply congrArg Sum.inr
    apply Fin.ext
    dsimp [edge, b, j] at *
    omega
  rintro _ ⟨l, rfl⟩ first last
  have mi : l.val ≠ 0 := fun e => first (congrArg Sum.inr (Fin.ext e))
  have ma : l.val ≠ n+1 := fun e => last (congrArg Sum.inr (Fin.ext e))
  let i : Fin (n+2) := ⟨l.val-1, by omega⟩
  let j : Fin (n+2) := ⟨l.val+1, by omega⟩
  refine ⟨_, Set.mem_range_self i, _, Set.mem_range_self j, ?_, ?_, .inl rfl, ?_⟩
  · intro eq
    have := congrArg Fin.val (Sum.inr.inj eq)
    dsimp [i, j] at this
    omega
  · right
    dsimp [i]
    omega
  rintro _ ⟨m, rfl⟩ (e | e)
  · exact .inr (congrArg Sum.inr (Fin.ext e.symm))
  left
  apply congrArg Sum.inr
  apply Fin.ext
  dsimp [i]
  omega

private theorem certify (inj : Function.Injective f) : Cert (edge H f) (data H n) (path H n) := by
  refine ⟨?_, ?_, degrees H f, ?_, ?_⟩
  · rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    contradiction
  · rintro S _ ⟨i, rfl⟩ hi cl _ ⟨j, rfl⟩
    exact walk H f S cl i j hi
  · rintro _ ⟨x, rfl⟩
    refine ⟨_, Set.mem_range_self (f x), rfl, ?_⟩
    rintro _ ⟨j, rfl⟩ e
    exact congrArg Sum.inr (Eq.symm e)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _ ⟨i, rfl⟩ ex ey
  exact congrArg Sum.inl (inj (Eq.trans ex (Eq.symm ey)))

end PathWitness

/-- Add a fresh path with two spare vertices, so that the construction
    works for empty and one-vertex graphs too. -/
theorem augment (H : Graph) :
    ∃ (F : Graph) (D P : Set F.B), Cert F.E D P ∧
      ∃ e : H.B ≃ ↥D, ∀ x y, H.E x y ↔ F.E (e x).val (e y).val := by
  obtain ⟨n, ⟨u⟩⟩ := Finite.exists_equiv_fin H.B
  let f : H.B → Fin (n+2) := fun x => ⟨(u x).val, by omega⟩
  have inj : Function.Injective f :=
    fun x y e => u.injective (Fin.ext (congrArg (fun z : Fin (n+2) => z.val) e))
  exact ⟨PathWitness.graph H f, PathWitness.data H n, PathWitness.path H n,
    PathWitness.certify H f inj, Equiv.ofInjective Sum.inl Sum.inl_injective,
    fun _ _ => Iff.rfl⟩

end Seese
