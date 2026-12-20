module

public import Seese.CliqueWidth
public import Seese.Transduction
public import Mathlib.Data.Set.Card

/-! Section 10.3. We use an ordinary MSO formula with two tuples of
vertex variables and a fixed finite number of unary predicates. The
Paszke-Pilipczuk trace bound is an explicit hypothesis. -/

@[expose] public section

namespace Seese

variable {p q k : ℕ}

/-- The first p arguments are the object tuple and the last q are the
parameter tuple. The k unary predicates are held fixed in each graph. -/
def PlainMSO.partitioned (φ : PlainMSO (p + q) k) (G : Graph) (s : Fin k → Set G.B)
    (x : Fin p → G.B) (y : Fin q → G.B) : Prop :=
  φ.holds G.asMatrix (Fin.append x y) s

/-- All subsets of a sample must be realized in the same colored graph.
The formula, its arities and its vocabulary do not depend on n. -/
def PlainMSO.HasIP (φ : PlainMSO (p + q) k) (C : Set Graph) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ G ∈ C, ∃ (s : Fin k → Set G.B) (a : Fin n → Fin p → G.B)
    (b : Set (Fin n) → Fin q → G.B),
    ∀ i I, φ.partitioned G s (a i) (b I) ↔ i ∈ I

def MSODependent (C : Set Graph) : Prop :=
  ∀ (p q k : ℕ) (φ : PlainMSO (p + q) k), ¬ φ.HasIP C

/-- The trace of the definable set on the tuples with entries in A. -/
def PlainMSO.traceOn (φ : PlainMSO (p + q) k) (G : Graph) (s : Fin k → Set G.B)
    (A : Set G.B) (y : Fin q → G.B) : Set (Fin p → G.B) :=
  {x | (∀ i, x i ∈ A) ∧ φ.partitioned G s x y}

/-- Paszke and Pilipczuk, MFCS 2020, Theorem 1(i), restricted to MSO.
We use its version with finitely many unary predicates. In the proof on
pp. 78:9-10 one includes these as additional bits of the finite tree alphabet
in Theorem 12, since the interpreted vertices are nodes of that tree.
Only the vertex support of the sample is charged in the bound. -/
def Literature.PaszkePilipczuk : Prop :=
  ∀ C : Set Graph, (∃ w, ∀ G ∈ C, G.WidthLE w) →
    ∀ (p q k : ℕ) (φ : PlainMSO (p + q) k), ∃ c : ℕ, ∀ G ∈ C,
      ∀ (s : Fin k → Set G.B) (A : Set G.B), A.Nonempty →
        (Set.range (φ.traceOn G s A)).ncard ≤ c * A.ncard ^ q

namespace Dependence

/-- We need just one sample size for which the exponential exceeds the
given polynomial. Taking the size itself to be a power of two suffices. -/
private theorem larger (c q : ℕ) : ∃ n : ℕ, 0 < n ∧ c * n ^ q < 2 ^ n := by
  let m := c + q + q + 1
  have bound : c + (m + m) * q < 2 ^ (m + m) := by
    have le : c + (m + m) * q ≤ m * m := by
      calc
        _ ≤ m * 1 + (m + m) * q := Nat.add_le_add_right (by simp [m]; omega) _
        _ = m * (1 + (q + q)) := by rw [Nat.add_mul m m q, Nat.mul_add m 1, Nat.mul_add m q]
        _ ≤ m * m := Nat.mul_le_mul_left m (by unfold m; omega)
    rw [Nat.pow_add]
    exact lt_of_le_of_lt le (Nat.mul_self_lt_mul_self_iff.mpr Nat.lt_two_pow_self)
  refine ⟨2 ^ (m + m), Nat.pow_pos (by decide), ?_⟩
  have lt := Nat.pow_lt_pow_right (a := 2) (by decide) bound
  rw [Nat.pow_add 2 c, Nat.pow_mul] at lt
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)) lt

/-- Every sample shattered by a formula consists of different tuples. -/
private theorem distinct {G : Graph} {n : ℕ} {a : Fin n → Fin p → G.B}
    {b : Set (Fin n) → Fin q → G.B} {s : Fin k → Set G.B} {φ : PlainMSO (p + q) k}
    (h : ∀ i I, φ.partitioned G s (a i) (b I) ↔ i ∈ I) : Function.Injective a := by
  intro i j eq
  have hs := (h i {i}).mpr rfl
  rw [eq] at hs
  exact ((h j {i}).mp hs).symm

/-- Realizing every subset gives at least 2^n distinct traces. -/
private theorem lower {G : Graph} {n : ℕ} {a : Fin n → Fin p → G.B}
    {b : Set (Fin n) → Fin q → G.B} {s : Fin k → Set G.B} {φ : PlainMSO (p + q) k}
    (h : ∀ i I, φ.partitioned G s (a i) (b I) ↔ i ∈ I)
    {A : Set G.B} (ha : ∀ i j, a i j ∈ A) :
    2 ^ n ≤ (Set.range (φ.traceOn G s A)).ncard := by
  let f := φ.traceOn G s A ∘ b
  have mem (i : Fin n) (I : Set (Fin n)) : a i ∈ f I ↔ i ∈ I :=
    ⟨fun ht => (h i I).mp ht.2, fun hi => ⟨ha i, (h i I).mpr hi⟩⟩
  have inj : Function.Injective f := by
    intro I J eq
    ext i
    rw [← mem i I, ← mem i J, eq]
  have sub : Set.range f ⊆ Set.range (φ.traceOn G s A) := by
    rintro _ ⟨I, rfl⟩
    exact ⟨b I, rfl⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card,
    Fintype.card_set, Fintype.card_fin] at le
  exact le

theorem bounded (pp : Literature.PaszkePilipczuk) {C : Set Graph}
    (bounded : ∃ w, ∀ G ∈ C, G.WidthLE w) : MSODependent C := by
  intro p q k φ ip
  have hp : 0 < p := by
    obtain ⟨G, _, s, a, b, hs⟩ := ip 2 (by decide)
    by_contra hn
    have eq : a 0 = a 1 := by funext i; exact False.elim (hn (Nat.zero_lt_of_lt i.isLt))
    exact (by decide : (0 : Fin 2) ≠ 1) (distinct hs eq)
  obtain ⟨c, bound⟩ := pp C bounded p q k φ
  obtain ⟨n, hn, large⟩ := larger (c * p ^ q) q
  obtain ⟨G, hG, s, a, b, hs⟩ := ip n hn
  let supp : Fin p × Fin n → G.B := fun jk => a jk.2 jk.1
  let A := Set.range supp
  have ha (i : Fin n) (j : Fin p) : a i j ∈ A := ⟨(j, i), rfl⟩
  have ne : A.Nonempty := ⟨_, ha ⟨0, hn⟩ ⟨0, hp⟩⟩
  have size : A.ncard ≤ p * n := by
    have le := Set.ncard_image_le (s := Set.univ) (f := supp)
    rw [Set.image_univ, Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin] at le
    exact le
  apply large.not_ge
  calc
    2 ^ n ≤ _ := lower hs ha
    _ ≤ _ := bound G hG s A ne
    _ ≤ c * (p * n) ^ q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size q)
    _ = _ := by rw [Nat.mul_pow, Nat.mul_assoc]

/-- The two sides of the incidence graph are disjoint, even if a point
and a set happen to be represented by the same data. -/
def adjacent {n : ℕ} : Fin n ⊕ Set (Fin n) → Fin n ⊕ Set (Fin n) → Prop
  | .inl i, .inr I => i ∈ I
  | .inr I, .inl i => i ∈ I
  | _, _ => False

def incidence (n : ℕ) : Graph where
  B := Fin n ⊕ Set (Fin n)
  finiteVertices := inferInstance
  E := adjacent
  symm := by intro x y; cases x <;> cases y <;> exact id
  loopless := by intro x; cases x <;> exact id

private theorem slots {D : Type} (x y : D) :
    Fin.append (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) =
      fun i : Fin 2 => if i = 0 then x else y := by
  funext i
  have cases : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  rcases cases with rfl | rfl <;> rfl

/-- Apply the transduction to the incidence graph of all subsets of an
n-element set. Its output vertices are actual input vertices, so its edge
formula alone witnesses the independence property. -/
theorem binary_of_all {C : Set Graph} (h : TransducesAll C) :
    ∃ (k : ℕ) (φ : PlainMSO 2 k), φ.HasIP (p := 1) (q := 1) C := by
  obtain ⟨k, τ, all⟩ := h
  refine ⟨k, τ.edge, ?_⟩
  intro n _
  obtain ⟨G, hG, s, e, he⟩ := all (incidence n)
  let a : Fin n → G.B := fun i => (e (Sum.inl i)).val
  let b : Set (Fin n) → G.B := fun I => (e (Sum.inr I)).val
  refine ⟨G, hG, s, (fun i _ => a i), (fun I _ => b I), ?_⟩
  intro i I
  erw [PlainMSO.partitioned, slots (a i) (b I)]
  exact (he (Sum.inl i) (Sum.inr I)).symm

end Dependence

/-- Section 10.3. On every class of unbounded cliquewidth two free vertex
variables suffice. The number of unary colors can depend on the class. -/
theorem dependence_from_literature
    (main : ∀ C : Set Graph, UnboundedCliqueWidth C → TransducesAll C)
    (pp : Literature.PaszkePilipczuk) (C : Set Graph) :
    (MSODependent C ↔ ∃ w, ∀ G ∈ C, G.WidthLE w) ∧
    (UnboundedCliqueWidth C →
      ∃ (k : ℕ) (φ : PlainMSO 2 k), φ.HasIP (p := 1) (q := 1) C) := by
  have binary := fun h => Dependence.binary_of_all (main C h)
  refine ⟨⟨?_, Dependence.bounded pp⟩, binary⟩
  intro hd
  by_contra hu
  obtain ⟨k, φ, hip⟩ := binary hu
  exact hd 1 1 k φ hip

end Seese

#print axioms Seese.dependence_from_literature
