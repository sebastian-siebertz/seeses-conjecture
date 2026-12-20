module

public import Seese.MSO

/-! Finite lists of formulas and blocks of element quantifiers. -/

@[expose] public section

namespace Seese.MSO

variable {V S I : Type}

def yes : MSO V S := .all (.eq none none)

def andList (l : List I) (p : I → MSO V S) : MSO V S :=
  l.foldr (fun i q => .conj (p i) q) yes

theorem andList_iff (l : List I) (p : I → MSO V S) (M : RowMatrix) (v s) :
    (andList l p).holds M v s ↔ ∀ i ∈ l, (p i).holds M v s := by
  induction l with
  | nil => simp [andList, yes, all_holds, holds]
  | cons a l ih =>
    change (MSO.conj (p a) (andList l p)).holds M v s ↔ _
    simp [holds, ih]

def andFin {n : ℕ} (p : Fin n → MSO V S) : MSO V S := andList (List.finRange n) p

@[simp] theorem andFin_iff {n : ℕ} (p : Fin n → MSO V S) (M : RowMatrix) (v s) :
    (andFin p).holds M v s ↔ ∀ i, (p i).holds M v s := by
  simp only [andFin, andList_iff, List.mem_finRange, forall_const]

def orFin {n : ℕ} (p : Fin n → MSO V S) : MSO V S := .neg (andFin fun i => .neg (p i))

@[simp] theorem orFin_iff {n : ℕ} (p : Fin n → MSO V S) (M : RowMatrix) (v s) :
    (orFin p).holds M v s ↔ ∃ i, (p i).holds M v s := by
  simp [orFin, holds]

/-- Bind a tuple of n element variables in addition to the free variables V. -/
def exFin {V : Type} : (n : ℕ) → MSO (Fin n ⊕ V) S → MSO V S
  | 0, p => p.rename (Sum.elim Fin.elim0 id) id
  | n+1, p => .ex (exFin (V := Option V) n (p.rename
      (Sum.elim (Fin.cases (.inr none) Sum.inl) (fun u => .inr (some u))) id))

theorem exFin_iff (n : ℕ) (p : MSO (Fin n ⊕ V) S) (M : RowMatrix) (v s) :
    (exFin n p).holds M v s ↔ ∃ u : Fin n → M.B, p.holds M (Sum.elim u v) s := by
  induction n generalizing V with
  | zero =>
    have e (u : Fin 0 → M.B) : v ∘ Sum.elim (Fin.elim0 : Fin 0 → V) id = Sum.elim u v := by
      funext i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => rfl
    simp only [exFin, holds, Function.comp_id]
    exact ⟨fun h => ⟨Fin.elim0, e _ ▸ h⟩, fun ⟨u,h⟩ => (e u).symm ▸ h⟩
  | succ n ih =>
    simp only [exFin, holds, ih, Function.comp_id]
    constructor
    · rintro ⟨x, u, h⟩
      refine ⟨prepend x u, ?_⟩
      refine Eq.mp (congrArg (fun w => p.holds M w s) ?_) h
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl
    · rintro ⟨u,h⟩
      refine ⟨u 0, fun j => u j.succ, ?_⟩
      refine Eq.mp (congrArg (fun w => p.holds M w s) ?_) h
      funext i
      cases i with
      | inl i => cases i using Fin.cases <;> rfl
      | inr i => rfl

end Seese.MSO
