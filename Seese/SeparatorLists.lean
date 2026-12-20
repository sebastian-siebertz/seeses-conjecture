module

public import Seese.Forest

/-! Keep the description from the opposite end of the auxiliary graph.
    A choice of side then certifies both injectivity and acyclicity. -/

@[expose] public section

namespace Seese.Separator

variable {B κ : Type} {k h : ℕ} {X Y V S A : Set B} {dX dY : B → κ × List B}

open Classical in
noncomputable def mix (A : Set B) (dX dY : B → κ × List B) (x : B) : (Bool × κ) × List B :=
  if x ∈ A then ((true, (dY x).1), (dY x).2) else ((false, (dX x).1), (dX x).2)

theorem mixed (hX : GoodLists V X dX) (hY : GoodLists V Y dY)
    (left : X \ S ⊆ A) (right : ∀ y ∈ Y \ S, y ∉ A)
    (split : ∀ x y, x ∉ S → y ∉ S → ListGraph V dX dY x y → (x ∈ A ↔ y ∈ A)) :
    GoodLists (V \ S) S (mix A dX dY) := by
  classical
  have side {x y} (hx : x ∈ V \ S) (ny : y ∉ S) (mem : y ∈ (mix A dX dY x).2) :
      x ∈ A ↔ y ∈ A := by
    apply split x y hx.2 ny
    refine .inl ⟨hx.1, ?_⟩
    by_cases inA : x ∈ A
    · exact .inr (by simpa [mix, inA] using mem)
    exact .inl (by simpa [mix, inA] using mem)
  constructor
  · intro x hx y hy eq
    by_cases ax : x ∈ A <;> by_cases ay : y ∈ A <;>
      simp [mix, ax, ay] at eq
    · exact hY.inj hx.1 hy.1 (Prod.ext eq.1 eq.2)
    exact hX.inj hx.1 hy.1 (Prod.ext eq.1 eq.2)
  · intro x hx y mem
    by_cases sy : y ∈ S
    · exact .inr sy
    have same := side hx sy mem
    refine .inl ⟨?_, sy⟩
    by_cases ax : x ∈ A
    · simp [mix, ax] at mem
      exact (hY.entries hx.1 mem).resolve_right (fun hy => right y ⟨hy, sy⟩ (same.mp ax))
    simp [mix, ax] at mem
    exact (hX.entries hx.1 mem).resolve_right (fun hy => ax (same.mpr (left ⟨hy, sy⟩)))
  · obtain ⟨rx, lr⟩ := hX.acyclic
    obtain ⟨ry, rr⟩ := hY.acyclic
    refine ⟨fun x => if x ∈ A then ry x else rx x, ?_⟩
    intro x y hx hy mem
    have same := side hx hy.2 mem
    by_cases ax : x ∈ A
    · simp [mix, ax] at mem
      simpa only [ite_eq_left ax, ite_eq_left (same.mp ax)] using rr hx.1 hy.1 mem
    simp [mix, ax] at mem
    simpa only [ite_eq_right ax, ite_eq_right (mt same.mpr ax)] using lr hx.1 hy.1 mem

def pick {T : Type} (A : Set B) (x : B) (u v : T → Prop) (i : T) : Prop :=
  (x ∈ A ∧ v i) ∨ (x ∉ A ∧ u i)

def mixedColor (A : Set B) (cX cY : κ → B → Prop) (i : Bool × κ) (x : B) : Prop :=
  (x ∈ A ↔ i.1 = true) ∧ pick A x (fun j => cX j x) (fun j => cY j x) i.2

def mixedEntry (A : Set B) (pX pY : Fin k → B → B → Prop) (i : Fin k) (x y : B) : Prop :=
  pick A x (pX i x) (pY i x) y

open Forest

theorem read_mix {cX cY : κ → B → Prop} {pX pY : Fin k → B → B → Prop}
    (rx : Reads V dX cX pX) (ry : Reads V dY cY pY) :
    Reads (V \ S) (mix A dX dY) (mixedColor A cX cY) (mixedEntry A pX pY) := by
  intro x hx
  obtain ⟨lx, cx, px⟩ := rx _ hx.1
  obtain ⟨ly, cy, py⟩ := ry _ hx.1
  by_cases a : x ∈ A
  · refine ⟨by simpa [mix, a] using ly, ?_, ?_⟩
    · rintro ⟨b, i⟩
      cases b <;> simp [mixedColor, pick, mix, a, cy]
    intro i y
    simp [mixedEntry, pick, mix, a, py]
  refine ⟨by simpa [mix, a] using lx, ?_, ?_⟩
  · rintro ⟨b, i⟩
    cases b <;> simp [mixedColor, pick, mix, a, cx]
  intro i y
  simp [mixedEntry, pick, mix, a, px]

def LabelLt (m : Fin h → Set B) (x y : B) : Prop :=
  ∃ i j, x ∈ m i ∧ y ∈ m j ∧ i < j

def labels {S : Set B} (f : S → Fin h) (i : Fin h) : Set B :=
  {x | ∃ hx : x ∈ S, f ⟨x, hx⟩ = i}

theorem label_order {f : S → Fin h} (inj : Function.Injective f) :
    StrictOn S (LabelLt (labels f)) := by
  have lt {x y} (hx : x ∈ S) (hy : y ∈ S) :
      LabelLt (labels f) x y ↔ f ⟨x, hx⟩ < f ⟨y, hy⟩ := by
    constructor
    · rintro ⟨i, j, ⟨_, rfl⟩, ⟨_, rfl⟩, e⟩
      exact e
    exact fun e => ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩, e⟩
  refine ⟨fun _ h e => lt_irrefl _ ((lt h h).mp e), ?_, ?_⟩
  · exact fun _ _ _ a b c l r => (lt a c).mpr (lt_trans ((lt a b).mp l) ((lt b c).mp r))
  intro x y hx hy ne
  have diff : f ⟨x, hx⟩ ≠ f ⟨y, hy⟩ := fun e => ne (congrArg Subtype.val (inj e))
  exact (lt_or_gt_of_ne diff).imp (lt hx hy).mpr (lt hy hx).mpr

end Seese.Separator
