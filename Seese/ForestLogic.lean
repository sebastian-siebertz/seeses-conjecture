module

public import Seese.ForestDefs

/-! Closure rules for defining the forest order by formulas on the input graph.
    A predicate may use any fixed finite list of names. The only fresh set
    quantifier needed for reachability ranges over sets closed under an edge. -/

@[expose] public section

namespace Seese.Forest

variable {L I J : Type}

abbrev Pred (L : Type) := ∀ G : Graph, (L → Set G.B) → Set G.B
abbrev Rel (L : Type) := ∀ G : Graph, (L → Set G.B) → G.B → G.B → Prop

def Def (P : ∀ G : Graph, (L → Set G.B) → (I → G.B) → Prop) : Prop :=
  ∃ φ : MSO I L, ∀ G : Graph, ∀ s v, φ.holds G.asMatrix v s ↔ P G s v

def Unary (U : Pred L) : Prop :=
  ∀ ⦃I : Type⦄ (x : I), Def (fun G s v => v x ∈ U G s)

def Binary (R : Rel L) : Prop :=
  ∀ ⦃I : Type⦄ (x y : I), Def (fun G s v => R G s (v x) (v y))

namespace Def

variable {P Q : ∀ G : Graph, (L → Set G.B) → (I → G.B) → Prop}

theorem congr (a : Def P) (h : ∀ G s v, P G s v ↔ Q G s v) : Def Q := by
  obtain ⟨φ, hp⟩ := a
  exact ⟨φ, fun G s v => (hp G s v).trans (h G s v)⟩

theorem eq (L : Type) (x y : I) : Def (fun (G : Graph) (_ : L → Set G.B) v => v x = v y) :=
  ⟨.eq x y, fun _ _ _ => Iff.rfl⟩

theorem mem (j : L) (x : I) : Def (fun _ s v => v x ∈ s j) :=
  ⟨.mem x j, fun _ _ _ => Iff.rfl⟩

theorem truth : Def (fun (G : Graph) (_ : L → Set G.B) (_ : I → G.B) => True) :=
  ⟨.all (.eq none none), by simp [MSO.holds]⟩

theorem neg (a : Def P) : Def (fun G s v => ¬ P G s v) := by
  obtain ⟨φ, hp⟩ := a
  exact ⟨.neg φ, fun G s v => not_congr (hp G s v)⟩

theorem const (L I : Type) (p : Prop) :
    Def (fun (G : Graph) (_ : L → Set G.B) (_ : I → G.B) => p) := by
  by_cases h : p
  · exact truth.congr (by simp [h])
  exact truth.neg.congr (by simp [h])

theorem and (a : Def P) (b : Def Q) : Def (fun G s v => P G s v ∧ Q G s v) := by
  obtain ⟨φ, hp⟩ := a
  obtain ⟨ψ, hq⟩ := b
  exact ⟨.conj φ ψ, fun G s v => and_congr (hp G s v) (hq G s v)⟩

theorem imp (a : Def P) (b : Def Q) : Def (fun G s v => P G s v → Q G s v) :=
  (a.and b.neg).neg.congr (by simp)

theorem or (a : Def P) (b : Def Q) : Def (fun G s v => P G s v ∨ Q G s v) :=
  (a.neg.imp b).congr (by simp [or_iff_not_imp_left])

theorem iff (a : Def P) (b : Def Q) : Def (fun G s v => P G s v ↔ Q G s v) :=
  ((a.imp b).and (b.imp a)).congr (by simp [iff_iff_implies_and_implies])

theorem ex {D : ∀ G : Graph, (L → Set G.B) → (Option I → G.B) → Prop} (d : Def D) :
    Def (fun G s v => ∃ x, D G s (bindOne x v)) := by
  obtain ⟨φ, h⟩ := d
  exact ⟨.ex φ, fun G s v => exists_congr fun x => h G s _⟩

theorem all {D : ∀ G : Graph, (L → Set G.B) → (Option I → G.B) → Prop} (d : Def D) :
    Def (fun G s v => ∀ x, D G s (bindOne x v)) :=
  d.neg.ex.neg.congr (by simp)

theorem list_all (l : List J) {D : J → ∀ G : Graph, (L → Set G.B) → (I → G.B) → Prop}
    (d : ∀ j ∈ l, Def (D j)) : Def (fun G s v => ∀ j ∈ l, D j G s v) := by
  induction l with
  | nil => exact truth.congr (by simp)
  | cons j l ih =>
    exact ((d j List.mem_cons_self).and (ih (fun k hk =>
      d k (List.mem_cons_of_mem _ hk)))).congr (by simp)

theorem finite_all [Finite J] {D : J → ∀ G : Graph, (L → Set G.B) → (I → G.B) → Prop}
    (d : ∀ j, Def (D j)) : Def (fun G s v => ∀ j, D j G s v) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have full : ∀ j : J, j ∈ List.ofFn e.symm := fun j =>
    List.mem_ofFn.mpr ⟨e j, e.symm_apply_apply j⟩
  exact (list_all (List.ofFn e.symm) (fun j _ => d j)).congr
    (by intros; exact ⟨fun h j => h j (full j), fun h j _ => h j⟩)

theorem finite_ex [Finite J] {D : J → ∀ G : Graph, (L → Set G.B) → (I → G.B) → Prop}
    (d : ∀ j, Def (D j)) : Def (fun G s v => ∃ j, D j G s v) :=
  (finite_all (fun j => (d j).neg)).neg.congr (by simp)

end Def

theorem Binary.eval (φ : GraphFormula J) (f : J → L) :
    Binary (fun G s => GraphFormula.eval φ G (s ∘ f)) := by
  intro I x y
  refine ⟨φ.rename (fun b => if b then y else x) f, ?_⟩
  intro G s v
  have e : v ∘ (fun b : Bool => if b then y else x) = fun b : Bool => if b then v y else v x := by
    funext b
    cases b <;> rfl
  rw [MSO.holds, e]
  rfl

theorem Binary.formula {R : Rel L} (h : Binary R) :
    ∃ φ : GraphFormula L, ∀ G s x y, GraphFormula.eval φ G s x y ↔ R G s x y := by
  obtain ⟨φ, hφ⟩ := h false true
  exact ⟨φ, fun G s x y => hφ G s (fun b => if b then y else x)⟩

theorem Binary.reach {R : Rel L} (h : Binary R) :
    Binary (fun G s => Relation.ReflTransGen (R G s)) := by
  obtain ⟨φ, hφ⟩ := h.formula
  intro I x y
  let step : MSO (Option (Option I)) (Option L) :=
    φ.rename (fun b => if b then none else some none) some
  let closed : MSO I (Option L) :=
    .all (.all (.imp (.mem (some none) none) (.imp step (.mem none none))))
  refine ⟨.allSet (.imp (.mem x none) (.imp closed (.mem y none))), ?_⟩
  intro G s v
  have close (U : Set G.asMatrix.B) : closed.holds G.asMatrix v (bindOne U s) ↔
      ∀ a ∈ U, ∀ b, R G s a b → b ∈ U := by
    have step_iff (a b : G.asMatrix.B) :
        step.holds G.asMatrix (bindOne b (bindOne a v)) (bindOne U s) ↔ R G s a b := by
      have e : bindOne b (bindOne a v) ∘ (fun i : Bool => if i then none else some none) =
          fun i : Bool => if i then b else a := by
        funext i
        cases i <;> rfl
      unfold step; erw [MSO.holds, e]
      exact hφ G s a b
    unfold closed
    simp only [MSO.all_holds, MSO.imp_holds, step_iff]
    change (∀ a b, a ∈ U → R G s a b → b ∈ U) ↔ _
    exact ⟨fun h a ha b => h a b ha, fun h a b ha => h a ha b⟩
  simp only [MSO.allSet_holds, MSO.imp_holds, close]
  change (∀ U : Set G.B, v x ∈ U → (∀ a ∈ U, ∀ b, R G s a b → b ∈ U) → v y ∈ U) ↔ _
  constructor
  · intro test
    exact test (Set.ofPred (Relation.ReflTransGen (R G s) (v x))) (.refl)
      (fun a ha b ab => Relation.ReflTransGen.tail ha ab)
  intro path U hx stepU
  have follow {a b : G.B} (p : Relation.ReflTransGen (R G s) a b) (ha : a ∈ U) : b ∈ U := by
    induction p with
    | refl => exact ha
    | tail _ edge ih => exact stepU _ ih _ edge
  exact follow path hx

end Seese.Forest
