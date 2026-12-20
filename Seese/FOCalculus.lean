module

public import Seese.Patterns
public import Seese.MSO

/-! First-order definability with named parameters. A fixed finite set of
    names represents the slots of a tuple, independent of the matrix. The
    names may be identified, reordered, or put in a larger context. The
    final formulas are ordinary FO formulas with no unary marks. -/

@[expose] public section

namespace Seese.FO

variable {I J : Type}

/-- A relation on a finite tuple can be expressed in every numbering of its
    parameters by variables. Quantifying over numberings simplifies substitution. -/
def Definable (P : ∀ M : RowMatrix, (I → M.B) → Prop) : Prop :=
  ∀ (k : ℕ) (f : I → Fin k), ∃ φ : FO 0 k, ∀ (M : RowMatrix) (v : Fin k → M.B),
    φ.holds M Fin.elim0 v ↔ P M (v ∘ f)

/-- A test has one further argument for the row or column being tested. -/
def DefTest (R : ∀ M : RowMatrix, (I → M.B) → M.B → Prop) : Prop :=
  Definable (fun M (v : Option I → M.B) => R M (v ∘ some) (v none))

namespace Definable

variable {P Q : ∀ M : RowMatrix, (I → M.B) → Prop}

theorem congr (hp : Definable P) (h : ∀ M v, P M v ↔ Q M v) : Definable Q := by
  intro k f
  obtain ⟨φ, hφ⟩ := hp k f
  exact ⟨φ, fun M v => (hφ M v).trans (h M _)⟩

theorem reindex (hp : Definable P) (g : I → J) :
    Definable (fun M (v : J → M.B) => P M (v ∘ g)) := by
  intro k f
  exact hp k (f ∘ g)

theorem eq (a b : I) : Definable (fun _ v => v a = v b) :=
  fun _ f => ⟨.equal (f a) (f b), fun _ _ => Iff.rfl⟩

theorem col (a : I) : Definable (fun M v => v a ∈ M.V) :=
  fun _ f => ⟨.column (f a), fun _ _ => Iff.rfl⟩

theorem entry (a b : I) : Definable (fun M v => M.E (v a) (v b)) :=
  fun _ f => ⟨.entry (f a) (f b), fun _ _ => Iff.rfl⟩

theorem truth : Definable (fun (M : RowMatrix) (_ : I → M.B) => True) :=
  fun _ _ => ⟨.neg (.ex (.neg (.equal 0 0))), by simp [FO.holds]⟩

theorem neg (hp : Definable P) : Definable (fun M v => ¬ P M v) := by
  intro k f
  obtain ⟨φ, hφ⟩ := hp k f
  exact ⟨.neg φ, fun M v => not_congr (hφ M v)⟩

theorem const (p : Prop) : Definable (fun (M : RowMatrix) (_ : I → M.B) => p) := by
  by_cases h : p
  · exact truth.congr (by simp [h])
  exact truth.neg.congr (by simp [h])

theorem and (hp : Definable P) (hq : Definable Q) :
    Definable (fun M v => P M v ∧ Q M v) := by
  intro k f
  obtain ⟨φ, hφ⟩ := hp k f
  obtain ⟨ψ, hψ⟩ := hq k f
  exact ⟨.conj φ ψ, fun M v => and_congr (hφ M v) (hψ M v)⟩

theorem imp (hp : Definable P) (hq : Definable Q) :
    Definable (fun M v => P M v → Q M v) :=
  (hp.and hq.neg).neg.congr (by simp)

theorem or (hp : Definable P) (hq : Definable Q) :
    Definable (fun M v => P M v ∨ Q M v) :=
  (hp.neg.imp hq).congr (by simp [or_iff_not_imp_left])

theorem iff (hp : Definable P) (hq : Definable Q) :
    Definable (fun M v => P M v ↔ Q M v) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by simp [iff_iff_implies_and_implies])

theorem ex {D : ∀ M : RowMatrix, (Option I → M.B) → Prop} (hd : Definable D) :
    Definable (fun M v => ∃ x, D M (bindOne x v)) := by
  intro k f
  let g : Option I → Fin (k+1) := bindOne 0 (Fin.succ ∘ f)
  obtain ⟨φ, hφ⟩ := hd _ g
  refine ⟨.ex φ, ?_⟩
  intro M v
  rw [FO.holds]
  apply exists_congr
  intro x
  rw [hφ]
  have e : prepend x v ∘ g = bindOne x (v ∘ f) := by
    funext a
    cases a <;> simp [g, bindOne, prepend]
  rw [e]

theorem all {D : ∀ M : RowMatrix, (Option I → M.B) → Prop} (hd : Definable D) :
    Definable (fun M v => ∀ x, D M (bindOne x v)) :=
  hd.neg.ex.neg.congr (by simp)

theorem list_all (l : List J) {D : J → ∀ M : RowMatrix, (I → M.B) → Prop}
    (hd : ∀ j ∈ l, Definable (D j)) :
    Definable (fun M v => ∀ j ∈ l, D j M v) := by
  induction l with
  | nil => exact truth.congr (by simp)
  | cons j l ih =>
    exact ((hd j List.mem_cons_self).and (ih (fun k hk =>
      hd k (List.mem_cons_of_mem _ hk)))).congr (by simp)

theorem finite_all [Finite J] {D : J → ∀ M : RowMatrix, (I → M.B) → Prop}
    (hd : ∀ j, Definable (D j)) :
    Definable (fun M v => ∀ j, D j M v) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have full : ∀ j : J, j ∈ List.ofFn e.symm := fun j =>
    List.mem_ofFn.mpr ⟨e j, e.symm_apply_apply j⟩
  exact (list_all (List.ofFn e.symm) (fun j _ => hd j)).congr
    (by intros; exact ⟨fun h j => h j (full j), fun h j _ => h j⟩)

theorem finite_ex [Finite J] {D : J → ∀ M : RowMatrix, (I → M.B) → Prop}
    (hd : ∀ j, Definable (D j)) :
    Definable (fun M v => ∃ j, D j M v) :=
  (finite_all (fun j => (hd j).neg)).neg.congr (by simp)

end Definable

/-- Reindex free variables, shifting the renaming when we cross a quantifier. -/
def rename {m k : ℕ} (f : Fin m → Fin k) : FO 0 m → FO 0 k
  | .equal i j => .equal (f i) (f j)
  | .column i => .column (f i)
  | .entry i j => .entry (f i) (f j)
  | .marked c _ => c.elim0
  | .neg φ => .neg (rename f φ)
  | .conj φ ψ => .conj (rename f φ) (rename f ψ)
  | .ex φ => .ex (rename (prepend 0 (Fin.succ ∘ f)) φ)

theorem holds_rename {m k : ℕ} (f : Fin m → Fin k) (φ : FO 0 m) (M : RowMatrix)
    (v : Fin k → M.B) :
    (rename f φ).holds M Fin.elim0 v ↔ φ.holds M Fin.elim0 (v ∘ f) := by
  induction φ generalizing k with
  | equal | column | entry => rfl
  | marked c _ => exact c.elim0
  | neg _ ih => exact not_congr (ih _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _) (ih' _ _)
  | ex φ ih =>
    rw [rename, FO.holds, FO.holds]
    apply exists_congr
    intro x
    rw [ih]
    have eq : prepend x v ∘ prepend 0 (Fin.succ ∘ f) = prepend x (v ∘ f) := by
      funext i
      induction i using Fin.cases with
      | zero => rfl
      | succ i => simp [prepend]
    rw [eq]

theorem Definable.fromFO {n : ℕ} (φ : FO 0 n) (u : Fin n → I) :
    Definable (fun M (v : I → M.B) => φ.holds M Fin.elim0 (v ∘ u)) :=
  fun _ f => ⟨rename (f ∘ u) φ, fun M v => holds_rename _ _ M v⟩

theorem Definable.fin_all {n : ℕ} {D : Fin n → ∀ M : RowMatrix, (I → M.B) → Prop}
    (hd : ∀ j, Definable (D j)) :
    Definable (fun M v => ∀ j, D j M v) := by
  let _ : Finite (Fin n) := .intro (Equiv.refl _)
  exact finite_all hd

namespace DefTest

variable {R : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}

/-- Use a test at any specified tuple of variables. -/
theorem apply (h : DefTest R) (u : I → J) (z : J) :
    Definable (fun M v => R M (v ∘ u) (v z)) :=
  Definable.reindex h (bindOne z u)

/-- Give the distinguished point slot zero and use a specified enumeration
    of the parameter names for the remaining slots. -/
theorem toTest (h : DefTest R) {n : ℕ} (e : I ≃ Fin n) :
    ∃ φ : FO 0 (n+1), ∀ (M : RowMatrix) (u : I → M.B) (z : M.B),
      φ.test M (u ∘ e.symm) z ↔ R M u z := by
  let f : Option I → Fin (n+1) := bindOne 0 (Fin.succ ∘ e)
  obtain ⟨φ, hφ⟩ := h (n+1) f
  refine ⟨φ, ?_⟩
  intro M u z
  have eq : (prepend z (u ∘ e.symm) ∘ f) ∘ some = u := by
    funext a
    simp [f, bindOne, prepend]
  rw [FO.test, hφ]
  change R M ((prepend z (u ∘ e.symm) ∘ f) ∘ some) z ↔ R M u z
  rw [eq]

theorem finTest {n : ℕ} {T : ∀ M : RowMatrix, (Fin n → M.B) → M.B → Prop}
    (h : DefTest T) :
    ∃ φ : FO 0 (n+1), ∀ (M : RowMatrix) (u : Fin n → M.B) (z : M.B),
      φ.test M u z ↔ T M u z :=
  h.toTest (Equiv.refl _)

/-- Reindex the parameters while keeping the distinguished point. -/
theorem reindex (h : DefTest R) (u : I → J) :
    DefTest (fun M (v : J → M.B) => R M (v ∘ u)) :=
  h.apply (some ∘ u) none

theorem neg (h : DefTest R) : DefTest (fun M v z => ¬ R M v z) :=
  Definable.neg h

theorem inter {S : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}
    (h : DefTest R) (hs : DefTest S) : DefTest (fun M v z => R M v z ∧ S M v z) :=
  Definable.and h hs

theorem subset {S : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}
    (h : DefTest R) (hs : DefTest S) :
    Definable (fun M v => ∀ z, R M v z → S M v z) :=
  (Definable.imp h hs).all

theorem fromFO {n : ℕ} (φ : FO 0 (n+1)) :
    DefTest (fun M u z => φ.test M u z) := by
  let f : Fin (n+1) → Option (Fin n) := prepend none some
  apply (Definable.fromFO φ f).congr
  intro M v
  have eq : v ∘ f = prepend (v none) (v ∘ some) := by
    funext a
    induction a using Fin.cases with
    | zero => rfl
    | succ i => simp [f, prepend]
  rw [eq]
  rfl

end DefTest

/-- A set of rows described by an FO test using the named parameters. -/
abbrev DefSet (F : ∀ M : RowMatrix, (I → M.B) → Set M.B) : Prop :=
  DefTest (fun M v x => x ∈ F M v)

namespace DefSet

variable {F G : ∀ M : RowMatrix, (I → M.B) → Set M.B}

theorem reindex (h : DefSet F) (u : I → J) :
    DefSet (fun M (v : J → M.B) => F M (v ∘ u)) :=
  DefTest.reindex h u

theorem apply (h : DefSet F) (u : I → J) (z : J) :
    Definable (fun M v => v z ∈ F M (v ∘ u)) :=
  DefTest.apply h u z

theorem inter (h : DefSet F) (g : DefSet G) :
    DefSet (fun M v => F M v ∩ G M v) :=
  DefTest.inter h g

theorem subset (h : DefSet F) (g : DefSet G) :
    Definable (fun M v => F M v ⊆ G M v) := by
  apply (DefTest.subset h g).congr
  intro M v
  exact ⟨fun h _ h' => h _ h', fun h _ h' => h h'⟩

theorem univ : DefSet (fun (M : RowMatrix) (_ : I → M.B) => Set.univ) :=
  Definable.truth

end DefSet

end Seese.FO

namespace Seese

/-- Apply the cited square exclusion directly to predicates on named tuples. -/
theorem SquareExclusion.definable {I J : Type} [Finite I] [Finite J] {C : Set RowMatrix}
    (hC : SquareExclusion C)
    {R : ∀ M : RowMatrix, (I → M.B) → M.B → Prop}
    {T : ∀ M : RowMatrix, (J → M.B) → M.B → Prop}
    (hr : FO.DefTest R) (ht : FO.DefTest T) :
    ∃ p : ℕ, ∀ M ∈ C, ¬ HasPattern (R M) (T M) p p := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨_, ⟨f⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨φ, hφ⟩ := hr.toTest e
  obtain ⟨ψ, hψ⟩ := ht.toTest f
  obtain ⟨p, hp⟩ := hC φ ψ
  refine ⟨p, ?_⟩
  rintro M hM ⟨u, y, d, a⟩
  apply hp M hM
  refine ⟨fun i => u i ∘ e.symm, fun j => y j ∘ f.symm, d, ?_⟩
  intro i j
  simpa only [hφ, hψ] using a i j

end Seese
