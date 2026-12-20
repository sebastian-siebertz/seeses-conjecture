module

public import Seese.CountingOrder

/-! A common notation with named variables for composing MSO and CMSO.
The Boolean flag permits counting atoms exactly in the second language. -/

@[expose] public section

namespace Seese.Copy

inductive Form (q : Bool) : Type → Type → Type 1 where
  | eq {V S} : V → V → Form q V S
  | edge {V S} : V → V → Form q V S
  | mem {V S} : V → S → Form q V S
  | res {V S} : q = true → S → (p : ℕ) → Fin (p+1) → Form q V S
  | neg {V S} : Form q V S → Form q V S
  | conj {V S} : Form q V S → Form q V S → Form q V S
  | ex {V S} : Form q (Option V) S → Form q V S
  | exSet {V S} : Form q V (Option S) → Form q V S
  | rename {V S W T} : Form q V S → (V → W) → (S → T) → Form q W T

namespace Form

variable {V S W T : Type} {q : Bool} {m k : ℕ}

def eval {V S : Type} (φ : Form q V S) (G : Graph) (v : V → G.B) (s : S → Set G.B) : Prop :=
  match φ with
  | .eq x y => v x = v y
  | .edge x y => G.E (v x) (v y)
  | .mem x z => v x ∈ s z
  | .res _ a p r => Nat.card ↥(s a) % (p+1) = r.val
  | .neg ψ => ¬ ψ.eval G v s
  | .conj ψ θ => ψ.eval G v s ∧ θ.eval G v s
  | .ex ψ => ∃ x, ψ.eval G (bindOne x v) s
  | .exSet ψ => ∃ A, ψ.eval G v (bindOne A s)
  | .rename ψ f g => ψ.eval G (v ∘ f) (s ∘ g)

def fromM {m k : ℕ} {V S : Type} (φ : PlainMSO m k) (f : Fin m → V) (g : Fin k → S) :
    Form q V S :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .col x => .eq (f x) (f x)
  | .entry x y => .edge (f x) (f y)
  | .mem x z => .mem (f x) (g z)
  | .neg ψ => .neg (fromM ψ f g)
  | .conj ψ θ => .conj (fromM ψ f g) (fromM θ f g)
  | .ex ψ => .ex (fromM ψ (prepend none (some ∘ f)) g)
  | .exSet ψ => .exSet (fromM ψ f (prepend none (some ∘ g)))

def fromC {m k : ℕ} {V S : Type} (φ : PlainCMSO m k) (f : Fin m → V) (g : Fin k → S) :
    Form true V S :=
  match φ with
  | .mso ψ => fromM ψ f g
  | .residue a p r => .res rfl (g a) p r
  | .neg ψ => .neg (fromC ψ f g)
  | .conj ψ θ => .conj (fromC ψ f g) (fromC θ f g)
  | .ex ψ => .ex (fromC ψ (prepend none (some ∘ f)) g)
  | .exSet ψ => .exSet (fromC ψ f (prepend none (some ∘ g)))

private theorem push {A : Type} (x : A) (v : V → A) (f : Fin m → V) :
    bindOne x v ∘ prepend none (some ∘ f) = prepend x (v ∘ f) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem fromM_eval (φ : PlainMSO m k) (f : Fin m → V) (g : Fin k → S)
    (G : Graph) (v : V → G.B) (s : S → Set G.B) :
    (fromM (q := q) φ f g).eval G v s ↔ φ.holds G.asMatrix (v ∘ f) (s ∘ g) := by
  induction φ generalizing V S with
  | eq | entry | mem => rfl
  | col => exact ⟨fun _ => Set.mem_univ _,fun _ => rfl⟩
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex _ ih | exSet _ ih =>
    simp only [fromM,eval,PlainMSO.holds]
    apply exists_congr
    intro x
    erw [ih,push]

theorem fromC_eval (φ : PlainCMSO m k) (f : Fin m → V) (g : Fin k → S)
    (G : Graph) (v : V → G.B) (s : S → Set G.B) :
    (fromC φ f g).eval G v s ↔ φ.holds G.asMatrix (v ∘ f) (s ∘ g) := by
  induction φ generalizing V S with
  | mso ψ => exact fromM_eval ψ _ _ _ _ _
  | residue => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex _ ih | exSet _ ih =>
    simp only [fromC,eval,PlainCMSO.holds]
    apply exists_congr
    intro x
    erw [ih,push]

def toM {m k : ℕ} {V S : Type} (φ : Form false V S) (f : V → Fin m) (g : S → Fin k) :
    PlainMSO m k :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .edge x y => .entry (f x) (f y)
  | .mem x z => .mem (f x) (g z)
  | .res h _ _ _ => nomatch h
  | .neg ψ => .neg (ψ.toM f g)
  | .conj ψ θ => .conj (ψ.toM f g) (θ.toM f g)
  | .ex ψ => .ex (ψ.toM (bindOne 0 (Fin.succ ∘ f)) g)
  | .exSet ψ => .exSet (ψ.toM f (bindOne 0 (Fin.succ ∘ g)))
  | .rename ψ u w => ψ.toM (f ∘ u) (g ∘ w)

def toC {m k : ℕ} {V S : Type} (φ : Form true V S) (f : V → Fin m) (g : S → Fin k) :
    PlainCMSO m k :=
  match φ with
  | .eq x y => .mso (.eq (f x) (f y))
  | .edge x y => .mso (.entry (f x) (f y))
  | .mem x z => .mso (.mem (f x) (g z))
  | .res _ a p r => .residue (g a) p r
  | .neg ψ => .neg (ψ.toC f g)
  | .conj ψ θ => .conj (ψ.toC f g) (θ.toC f g)
  | .ex ψ => .ex (ψ.toC (bindOne 0 (Fin.succ ∘ f)) g)
  | .exSet ψ => .exSet (ψ.toC f (bindOne 0 (Fin.succ ∘ g)))
  | .rename ψ u w => ψ.toC (f ∘ u) (g ∘ w)

private theorem pop {A : Type} (x : A) (v : Fin m → A) (f : V → Fin m) :
    prepend x v ∘ bindOne 0 (Fin.succ ∘ f) = bindOne x (v ∘ f) := by
  funext i
  cases i <;> rfl

theorem toM_eval (φ : Form false V S) (f : V → Fin m) (g : S → Fin k)
    (G : Graph) (v : Fin m → G.B) (s : Fin k → Set G.B) :
    (φ.toM f g).holds G.asMatrix v s ↔ φ.eval G (v ∘ f) (s ∘ g) := by
  induction φ generalizing m k with
  | eq | edge | mem => rfl
  | res h => contradiction
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex _ ih | exSet _ ih =>
    simp only [toM,eval,PlainMSO.holds]
    apply exists_congr
    intro x
    erw [ih,pop]
  | rename _ u w ih => exact ih (f ∘ u) (g ∘ w) v s

theorem toC_eval (φ : Form true V S) (f : V → Fin m) (g : S → Fin k)
    (G : Graph) (v : Fin m → G.B) (s : Fin k → Set G.B) :
    (φ.toC f g).holds G.asMatrix v s ↔ φ.eval G (v ∘ f) (s ∘ g) := by
  induction φ generalizing m k with
  | eq | edge | mem | res => rfl
  | neg _ ih => exact not_congr (ih _ _ _ _)
  | conj _ _ ih ih' => exact and_congr (ih _ _ _ _) (ih' _ _ _ _)
  | ex _ ih | exSet _ ih =>
    simp only [toC,eval,PlainCMSO.holds]
    apply exists_congr
    intro x
    erw [ih,pop]
  | rename _ u w ih => exact ih (f ∘ u) (g ∘ w) v s

end Form
end Seese.Copy
