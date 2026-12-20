module

public import Seese.CountingOrder

/-! The example after Corollary 24. A large edgeless graph and the graph
with one more vertex satisfy the same given MSO sentence. The proof moves
the extra point whenever a set quantifier splits the unused vertices. -/

@[expose] public section

namespace Seese.Edgeless

variable {A B : Type} {m k : ℕ}

def graph (A : Type) [Finite A] : Graph where
  B := A
  finiteVertices := inferInstance
  E _ _ := False
  loopless _ := id
  symm := fun {_ _} h => h

def reserve : {m k : ℕ} → PlainMSO m k → ℕ
  | _, _, .neg φ => reserve φ
  | _, _, .conj φ ψ => max (reserve φ) (reserve ψ)
  | _, _, .ex φ => reserve φ + 1
  | _, _, .exSet φ => 2 * (reserve φ + 1)
  | _, _, _ => 0

/-- The extra point f none has the same colors as every vertex in U.
No variable names a vertex of U. -/
structure Match (f : Option A ≃ B) (U : Set A)
    (v : Fin m → A) (s : Fin k → Set A) (w : Fin m → B) (t : Fin k → Set B) : Prop where
  vars : ∀ i, w i = f (some (v i))
  sets : ∀ i x, x ∈ s i ↔ f (some x) ∈ t i
  fresh : ∀ i, v i ∉ U
  same : ∀ i x, x ∈ U → (f (some x) ∈ t i ↔ f none ∈ t i)

variable {f : Option A ≃ B} {U : Set A}
    {v : Fin m → A} {s : Fin k → Set A} {w : Fin m → B} {t : Fin k → Set B}

theorem Match.addVertex (h : Match f U v s w t) (x : A) :
    Match f (U \ {x}) (prepend x v) s (prepend (f (some x)) w) t := by
  refine ⟨?_, h.sets, ?_, fun i a ha => h.same i a ha.1⟩
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact h.vars i
  · intro i hi
    cases i using Fin.cases with
    | zero => exact hi.2 rfl
    | succ i => exact h.fresh i hi.1

theorem Match.addSet (h : Match f U v s w t) (X : Set A) (Y : Set B)
    (V : Set A) (hu : V ⊆ U) (cor : ∀ x, x ∈ X ↔ f (some x) ∈ Y)
    (extra : ∀ x ∈ V, f (some x) ∈ Y ↔ f none ∈ Y) :
    Match f V v (prepend X s) w (prepend Y t) := by
  refine ⟨h.vars, ?_, fun i hi => h.fresh i (hu hi), ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact cor
    | succ i => exact h.sets i
  · intro i
    cases i using Fin.cases with
    | zero => exact extra
    | succ i => exact fun x hx => h.same i x (hu hx)

open scoped Classical in
noncomputable def exchange (f : Option A ≃ B) (z : A) : Option A ≃ B :=
  (Equiv.swap none (some z)).trans f

theorem exchange_none (f : Option A ≃ B) (z : A) : exchange f z none = f (some z) := by
  simp [exchange]

theorem exchange_self (f : Option A ≃ B) (z : A) : exchange f z (some z) = f none := by
  simp [exchange]

theorem exchange_other {x z : A} (f : Option A ≃ B) (h : x ≠ z) :
    exchange f z (some x) = f (some x) := by
  simp [exchange, Equiv.swap_apply_of_ne_of_ne, h]

theorem Match.move (h : Match f U v s w t) {z : A} (hz : z ∈ U) :
    Match (exchange f z) U v s w t := by
  refine ⟨fun i => (h.vars i).trans (exchange_other f (fun e : v i = z => h.fresh i (e.symm ▸ hz))).symm,
    ?_, h.fresh, ?_⟩
  · intro i x
    by_cases e : x = z
    · subst x
      rw [exchange_self]
      exact (h.sets i z).trans (h.same i z hz)
    · rw [exchange_other f e]
      exact h.sets i x
  · intro i x hx
    rw [exchange_none]
    by_cases e : x = z
    · subst x
      rw [exchange_self]
      exact (h.same i z hz).symm
    · rw [exchange_other f e]
      exact (h.same i x hx).trans (h.same i z hz).symm

variable [Finite A]

theorem enough (U : Set A) (x : A) {r : ℕ} (big : r + 1 ≤ U.ncard) :
    r ≤ (U \ {x}).ncard := by
  have le : U.ncard ≤ (insert x (U \ {x})).ncard := by
    refine Set.ncard_le_ncard ?_
    intro y hy
    by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr ⟨hy,e⟩
  exact Nat.le_of_succ_le_succ (big.trans (le.trans (Set.ncard_insert_le _ _)))

omit [Finite A] in
theorem split (U X : Set A) {r : ℕ} (big : 2 * (r+1) ≤ U.ncard) :
    ∃ V ⊆ U, r+1 ≤ V.ncard ∧ ∀ x ∈ V, ∀ y ∈ V, x ∈ X ↔ y ∈ X := by
  have eq : U = (U ∩ X) ∪ (U \ X) := by
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have le := Set.ncard_union_le (U ∩ X) (U \ X)
  rw [← eq] at le
  by_cases a : r + 1 ≤ (U ∩ X).ncard
  · exact ⟨U ∩ X, fun _ hx => hx.1, a, fun _ hx _ hy => iff_of_true hx.2 hy.2⟩
  · refine ⟨U \ X, fun _ hx => hx.1, by omega, fun _ hx _ hy => iff_of_false hx.2 hy.2⟩

variable [Finite B]

theorem indistinguishable (φ : PlainMSO m k) (h : Match f U v s w t)
    (big : reserve φ ≤ U.ncard) :
    φ.holds (graph A).asMatrix v s ↔ φ.holds (graph B).asMatrix w t := by
  induction φ generalizing f U with
  | eq i j =>
    change v i = v j ↔ w i = w j
    rw [h.vars, h.vars, f.injective.eq_iff, Option.some.injEq]
  | col i => exact iff_of_true (Set.mem_univ _) (Set.mem_univ _)
  | entry i j => exact Iff.rfl
  | mem i j =>
    change v i ∈ s j ↔ w i ∈ t j
    rw [h.vars, h.sets]
  | neg φ ih =>
    rw [reserve] at big
    exact not_congr (ih h big)
  | conj φ ψ l r =>
    rw [reserve, max_le_iff] at big
    exact and_congr (l h big.1) (r h big.2)
  | ex φ ih =>
    rw [reserve] at big
    simp only [PlainMSO.holds]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨f (some x), (ih (h.addVertex x) (enough _ _ big)).mp hx⟩
    · rintro ⟨y, hy⟩
      obtain ⟨a,rfl⟩ := f.surjective y
      cases a with
      | some x => exact ⟨x, (ih (h.addVertex x) (enough _ _ big)).mpr hy⟩
      | none =>
        obtain ⟨z,hz⟩ := (Set.ncard_pos (s := U)).mp (by omega)
        refine ⟨z, (ih ((h.move hz).addVertex z) (enough _ _ big)).mpr ?_⟩
        rwa [exchange_self]
  | exSet φ ih =>
    rw [reserve] at big
    simp only [PlainMSO.holds]
    constructor
    · rintro ⟨X,hx⟩
      obtain ⟨V,sub,large,constant⟩ := split U X big
      obtain ⟨z,hz⟩ := (Set.ncard_pos (s := V)).mp (by omega)
      let Y : Set B := {y | (f.symm y).getD z ∈ X}
      have corr : ∀ x, x ∈ X ↔ f (some x) ∈ Y := by
        intro x
        change x ∈ X ↔ (f.symm (f (some x))).getD z ∈ X
        rw [f.symm_apply_apply]
        rfl
      have extra : ∀ x ∈ V, f (some x) ∈ Y ↔ f none ∈ Y := by
        intro x hV
        change (f.symm (f (some x))).getD z ∈ X ↔ (f.symm (f none)).getD z ∈ X
        rw [f.symm_apply_apply, f.symm_apply_apply]
        exact constant x hV z hz
      exact ⟨Y, (ih (h.addSet X Y V sub corr extra) (by omega)).mp hx⟩
    · rintro ⟨Y,hy⟩
      obtain ⟨V,sub,large,constant⟩ := split U {x | f (some x) ∈ Y} big
      obtain ⟨z,hz⟩ := (Set.ncard_pos (s := V)).mp (by omega)
      let X : Set A := {x | exchange f z (some x) ∈ Y}
      have extra : ∀ x ∈ V \ {z}, exchange f z (some x) ∈ Y ↔ exchange f z none ∈ Y := by
        intro x hV
        rw [exchange_other f (show x ≠ z from hV.2), exchange_none]
        exact constant x hV.1 z hz
      have hh := (h.move (sub hz)).addSet X Y (V \ {z})
        (fun _ hx => sub hx.1) (fun _ => Iff.rfl) extra
      exact ⟨X, (ih hh (enough _ _ large)).mpr hy⟩

/-- Ask for a set that contains every vertex and has even cardinality. -/
def evenSentence : PlainCMSO 0 0 :=
  .exSet (.conj (.neg (.ex (.neg (.mso (.mem 0 0))))) (.residue 0 1 0))

theorem even_iff (G : Graph) :
    evenSentence.holds G.asMatrix Fin.elim0 Fin.elim0 ↔ Nat.card G.B % 2 = 0 := by
  change (∃ X : Set G.B, (¬ ∃ x, x ∉ X) ∧ Nat.card X % 2 = 0) ↔ _
  have univ : Nat.card (↥(Set.univ : Set G.B)) = Nat.card G.B :=
    Nat.card_congr (Equiv.Set.univ G.B)
  constructor
  · rintro ⟨X,h,e⟩
    have eq : X = Set.univ := Set.eq_univ_of_forall (fun x => by
      by_contra hn
      exact h ⟨x,hn⟩)
    rwa [eq,univ] at e
  · intro h
    exact ⟨Set.univ, fun ⟨_,bad⟩ => bad (Set.mem_univ _), by rwa [univ]⟩

/-- This gives counterexamples of two consecutive orders for each sentence. -/
theorem no_parity :
    ¬ ∃ φ : PlainMSO 0 0, ∀ G : Graph, (∀ x y, ¬ G.E x y) →
      (φ.holds G.asMatrix Fin.elim0 Fin.elim0 ↔ Nat.card G.B % 2 = 0) := by
  rintro ⟨φ, h⟩
  let n := 2 * reserve φ
  have match0 : Match (Equiv.refl (Option (Fin n))) Set.univ
      (m := 0) (k := 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have big : reserve φ ≤ (Set.univ : Set (Fin n)).ncard := by
    rw [Set.ncard_univ, Nat.card_fin]
    unfold n
    omega
  have same := indistinguishable φ match0 big
  have par := (h (graph (Fin n)) (fun _ _ => id)).symm.trans
      (same.trans (h (graph (Option (Fin n))) (fun _ _ => id)))
  change Nat.card (Fin n) % 2 = 0 ↔ Nat.card (Option (Fin n)) % 2 = 0 at par
  rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at par
  unfold n at par
  omega

end Seese.Edgeless
