module

public import Seese.Division
public import Seese.Activation

/-! Section 8.2. The outer search branches on known columns. In the proof
we select the branch containing the separating row t. The search tries all
branches, without using t or b. -/

@[expose] public section

namespace Seese.Collision

variable {M : RowMatrix} {F known : Set M.B} {r : M.B → ℕ} {a b t : M.B}

/-- The regions defined by successively fixing a bit of an available column. -/
inductive Region (M : RowMatrix) (A : ℕ → Set M.B) : ℕ → Set M.B → Prop where
  | start : Region M A 0 Set.univ
  | step {i F c} (j : Bool) : Region M A i F → c ∈ A i → c ∈ M.V →
      Region M A (i+1) (Side M F c j)

/-- In the row version of Lemma 21, the hidden tuple is the pair of targets. -/
def Separated (M : RowMatrix) (u : M.B × M.B) (y : M.B) : Prop :=
  bit M y u.1 ≠ bit M y u.2

def RowTest (M : RowMatrix) (j : Bool) (c y : M.B) : Prop :=
  bit M y c = j

def OnPath (M : RowMatrix) (t : M.B) (cols : Set M.B) (e : Σ _ : Bool, M.B) : Prop :=
  e.2 ∈ cols ∧ e.2 ∈ M.V ∧ e.1 = !(bit M t e.2)

/-- A full record of the outer search. The number of trials is determined by
the array bound q for single entry tests against the separating rows. The
inner bound p is chosen after q and may depend on the region formula.
The closure under trials is only required for consistent choices of bits. -/
structure PathSearch (M : RowMatrix) (r : M.B → ℕ) (a b : M.B)
    (known : Set M.B) (q : ℕ) (A : ℕ → Set M.B) : Prop where
  recorded : ∀ i < 2*q, A i ⊆ known
  inner : ∀ i < 2*q, ∀ F, Region M A i F →
    ∃ B ⊆ A i, ∃ p, 0 < p ∧ ∃ stages, DivisionSearch M r a b F B p stages
  trials : ∀ (e : Fin (2*q) → Σ _ : Bool, M.B),
    (∀ i, (e i).2 ∈ A i.val ∧ (e i).2 ∈ M.V) →
    (∀ i j, (e i).2 = (e j).2 → (e i).1 = (e j).1) →
    KnowsTrials (Separated M) (RowTest M) e q known


theorem Pair.outer_progress (h : Pair M r a b t)
    {A : ℕ → Set M.B} {q i : ℕ}
    (calls : PathSearch M r a b known q A) (hs : Agree M known a b)
    (hi : i < 2*q) (reg : Region M A i F) (ht : t ∈ F) :
    ∃ G, (Region M A (i+1) G ∧ t ∈ G) ∧
      Progress (Separated M (a,b)) (RowTest M) (OnPath M t (A i)) F G := by
  obtain ⟨_, sub, _, pos, _, inner⟩ := calls.inner i hi F reg
  obtain ⟨c, kc, vc, split⟩ := h.division ht pos inner (fun x hx => hs x (calls.recorded i hi (sub hx)))
  have miss : ¬ ∀ z ∈ Sep M F a b, bit M z c = bit M t c :=
    fun all => split ⟨_, all⟩
  obtain ⟨y, hy⟩ := Classical.not_forall.mp miss
  obtain ⟨sep, other⟩ := Classical.not_imp.mp hy
  refine ⟨Side M F c (bit M t c), ⟨reg.step _ (sub kc) vc, ht, rfl⟩,
    fun _ hz => hz.1, ⟨!(bit M t c),c⟩, ⟨sub kc,vc,rfl⟩, ?_, y, sep.1, sep.2,
    Bool.eq_not_of_ne other⟩
  intro z hz hrej
  exact (Bool.not_eq_self _).mp ((show bit M z c = !(bit M t c) from hrej).symm.trans hz.2)

/-- Following the region containing t gives one useful example per level.
Applying Lemma 21 to rows now contradicts equality on the recorded rows. -/
theorem Pair.impossible (h : Pair M r a b t)
    {A : ℕ → Set M.B} {q : ℕ} (pos : 0 < q)
    (calls : PathSearch M r a b known q A) (hs : Agree M known a b) :
    False := by
  have hit : ∃ y ∈ known, Separated M (a,b) y := by
    refine progress_hit (R := Separated M) (T := RowTest M) (u := (a,b))
      (state := fun i F => Region M A i F ∧ t ∈ F)
      (allowed := fun i => OnPath M t (A i)) (P := Set.univ)
      (n := 2*q) (p := q) [false,true] (by intro i; cases i <;> simp)
      (by omega) (Nat.le_refl _) ⟨.start, Set.mem_univ _⟩
      (fun _ hi _ step => h.outer_progress calls hs hi step.1 step.2) ?_
    intro es data
    refine calls.trials es (fun i => ⟨(data i).1, (data i).2.1⟩) ?_
    intro i j hc
    rw [(data i).2.2, (data j).2.2, hc]
  obtain ⟨y, hy, hne⟩ := hit
  exact hne (hs y hy)

/-- If two final descriptions coincide, they must come from the same
column. The activation order supplies a separating row in one orientation.
Only the orientation chosen in the proof is used. -/
theorem no_collision {D : Type*} (d : M.V → D) (act : M.ActivationOrder r)
    (runs : ∀ a b : M.V, d a = d b → a ≠ b →
      ∃ (known : Set M.B) (q : ℕ) (A : ℕ → Set M.B),
        0 < q ∧ PathSearch M r a.val b.val known q A ∧ Agree M known a.val b.val) :
    Function.Injective d := by
  intro u v eq
  apply Classical.byContradiction
  intro ne
  have valne : u.val ≠ v.val := fun he => ne (Subtype.ext he)
  obtain ⟨t, htu, htv, diff⟩ := act.separates u.property v.property valne
  have neq : bit M t u.val ≠ bit M t v.val := by
    intro he
    exact diff (by rw [← bit_one, ← bit_one, he])
  cases hu : bit M t u.val with
  | false =>
    have hv : bit M t v.val = true := by
      rw [hu] at neq
      exact Bool.eq_not_of_ne (Ne.symm neq)
    have h : Pair M r u.val v.val t := ⟨act.1,u.property,v.property,htu,htv,hu,hv⟩
    obtain ⟨_,_,_,pos,calls,hs⟩ := runs u v eq ne
    exact h.impossible pos calls hs
  | true =>
    have hv : bit M t v.val = false := by
      rw [hu] at neq
      exact Bool.eq_not_of_ne (Ne.symm neq)
    have h : Pair M r v.val u.val t := ⟨act.1,v.property,u.property,htv,htu,hv,hu⟩
    obtain ⟨_,_,_,pos,calls,hs⟩ := runs v u eq.symm (Ne.symm ne)
    exact h.impossible pos calls hs

end Seese.Collision
