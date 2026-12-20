module

public import Seese.Coding

/-! Primitive recursiveness of the backward translation on sentence
codes. The transduction is fixed. Its two given formulas may be as large
as needed without affecting the computability argument. -/

@[expose] public section

namespace Seese
namespace Code

variable {a b k m n : ℕ}

def shift (f : Fin m → ℕ) := prepend 0 (Nat.succ ∘ f)

private theorem shift_val (f : Fin m → Fin a) :
    shift (fun i => (f i).val) =
      fun i => (prepend 0 (Fin.succ ∘ f) i).val := by
  funext i
  cases i using Fin.cases <;> simp [shift,prepend]

/-- Code of a fixed formula after variable substitution. Its parameters
are natural numbers rather than bounded indices. -/
def subst {m n : ℕ} (φ : PlainMSO m n) (d : ℕ) (f : Fin m → ℕ) (g : Fin n → ℕ) : ℕ :=
  match φ with
  | .eq x y => node 0 d (f x) (f y)
  | .col x => node 1 d (f x) 0
  | .entry x y => node 2 d (f x) (f y)
  | .mem x c => node 3 d (f x) (g c)
  | .neg ψ => node 4 d (subst ψ d f g) 0
  | .conj ψ θ => node 5 d (subst ψ d f g) (subst θ d f g)
  | .ex ψ => node 6 d (subst ψ d (shift f) g) 0
  | .exSet ψ => node 7 d (subst ψ (d+1) f (shift g)) 0

theorem subst_eq (φ : PlainMSO m n) (f : Fin m → Fin a) (g : Fin n → Fin b) :
    subst φ b (fun i => (f i).val) (fun j => (g j).val) = (φ.reindex f g).code := by
  induction φ generalizing a b with
  | eq | col | entry | mem => rfl
  | neg _ ih => rw [subst,PlainMSO.reindex,PlainMSO.code,ih]
  | conj _ _ ih ih' => rw [subst,PlainMSO.reindex,PlainMSO.code,ih,ih']
  | ex _ ih | exSet _ ih => rw [subst,PlainMSO.reindex,PlainMSO.code,shift_val,ih]

variable {A : Type} [Primcodable A]

private theorem shift_prim {f : A → Fin m → ℕ} (hf : ∀ i, Primrec fun a => f a i)
    (i : Fin (m+1)) : Primrec (fun a => shift (f a) i) := by
  cases i using Fin.cases with
  | zero => exact Primrec.const 0
  | succ i =>
    simp only [shift,prepend,Fin.cases_succ,Function.comp_apply]
    exact Primrec.succ.comp (hf i)

theorem subst_prim (φ : PlainMSO m n) {d : A → ℕ} {f : A → Fin m → ℕ} {g : A → Fin n → ℕ}
    (hd : Primrec d) (hf : ∀ i, Primrec fun a => f a i) (hg : ∀ i, Primrec fun a => g a i) :
    Primrec (fun a => subst φ (d a) (f a) (g a)) := by
  induction φ generalizing d with
  | eq x y => exact node_prim (.const 0) hd (hf x) (hf y)
  | col x => exact node_prim (.const 1) hd (hf x) (.const 0)
  | entry x y => exact node_prim (.const 2) hd (hf x) (hf y)
  | mem x c => exact node_prim (.const 3) hd (hf x) (hg c)
  | neg _ ih => exact node_prim (.const 4) hd (ih hd hf hg) (.const 0)
  | conj _ _ ih ih' => exact node_prim (.const 5) hd (ih hd hf hg) (ih' hd hf hg)
  | ex _ ih => exact node_prim (.const 6) hd (ih hd (shift_prim hf) hg) (.const 0)
  | exSet _ ih =>
    exact node_prim (.const 7) hd (ih (Primrec.succ.comp hd) hf (shift_prim hg)) (.const 0)

/-- The first coordinate is the packed node without its final successor.
The other two coordinates carry recursively computed answers. -/
def translateNode (τ : GraphTransduction k) (p : ℕ × ℕ × ℕ) : ℕ :=
  let t := tag p.1
  let d := depth p.1
  let i := left p.1
  let j := right p.1
  let colors := fun c : Fin k => d + c.val
  if t = 2 then
    subst τ.edge (k+d) (fun x => if x = 0 then i else j) colors
  else if t = 4 then
    node 4 (k+d) p.2.1 0
  else if t = 5 then
    node 5 (k+d) p.2.1 p.2.2
  else if t = 6 then
    node 6 (k+d) (node 5 (k+d) (subst τ.domain (k+d) (fun _ => 0) colors) p.2.1) 0
  else if t = 7 then
    node 7 (k+d) p.2.1 0
  else node t (k+d) i j

theorem translateNode_prim (τ : GraphTransduction k) : Primrec (translateNode τ) := by
  let P := ℕ × ℕ × ℕ
  have t := tag_prim.comp (Primrec.fst (β := ℕ × ℕ))
  have d := depth_prim.comp (Primrec.fst (β := ℕ × ℕ))
  have i := left_prim.comp (Primrec.fst (β := ℕ × ℕ))
  have j := right_prim.comp (Primrec.fst (β := ℕ × ℕ))
  have a : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have b : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have depth' := Primrec.nat_add.comp (Primrec.const k) d
  have colors (c : Fin k) : Primrec (fun p : P => depth p.1 + c.val) :=
    Primrec.nat_add.comp d (.const c.val)
  have vars (x : Fin 2) : Primrec (fun p : P => if x = 0 then left p.1 else right p.1) := by
    by_cases h : x = 0
    · simp only [h,ite_true]
      exact i
    simp only [h,ite_false]
    exact j
  have dom := subst_prim τ.domain depth' (f := fun _ _ => 0) (fun _ => .const 0) colors
  exact Primrec.ite (Primrec.eq.comp t (.const 2)) (subst_prim τ.edge depth' vars colors)
    (Primrec.ite (Primrec.eq.comp t (.const 4)) (node_prim (.const 4) depth' a (.const 0))
    (Primrec.ite (Primrec.eq.comp t (.const 5)) (node_prim (.const 5) depth' a b)
    (Primrec.ite (Primrec.eq.comp t (.const 6))
      (node_prim (.const 6) depth' (node_prim (.const 5) depth' dom a) (.const 0))
    (Primrec.ite (Primrec.eq.comp t (.const 7)) (node_prim (.const 7) depth' a (.const 0))
      (node_prim t depth' i j)))))

theorem pull_code (τ : GraphTransduction k) (φ : PlainMSO m n) :
    fold (translateNode τ) φ.code = (τ.pull φ).code := by
  induction φ with
  | @entry m n x y =>
    rw [PlainMSO.code,fold_node]
    simp only [translateNode,tag,depth,left,right,Nat.unpair_pair,ite_true]
    have eq (z : Fin 2) :
        (if z = 0 then x.val else y.val) = (if z = 0 then x else y).val := by
      by_cases h : z = 0 <;> simp [h]
    simp_rw [eq]
    exact subst_eq τ.edge _ (GraphTransduction.mark n)
  | @ex m n ψ ih =>
    rw [PlainMSO.code,fold_node,ih,GraphTransduction.pull,PlainMSO.code,PlainMSO.code]
    simp only [translateNode,tag,depth,left,right,Nat.unpair_pair,ite_true]
    rw [← subst_eq]
    rfl
  | eq | col | mem | neg | conj | exSet =>
    simp [PlainMSO.code,fold_node,translateNode,tag,depth,left,right,GraphTransduction.pull,
      GraphTransduction.free, *]

def close : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => close k (node 4 k (node 7 k (node 4 (k+1) x 0) 0) 0)

theorem close_code (φ : PlainMSO 0 k) : close k φ.code = φ.close.code := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (.neg (.exSet (.neg φ)))

theorem close_prim (k : ℕ) : Primrec (close k) := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih =>
    exact ih.comp (node_prim (.const 4) (.const k)
      (node_prim (.const 7) (.const k)
        (node_prim (.const 4) (.const (k+1)) .id (.const 0)) (.const 0)) (.const 0))

end Code

/-- An explicit total primitive recursive transformation of natural
numbers that produces the required code on every input sentence. -/
theorem GraphTransduction.translate_prim {k : ℕ} (τ : GraphTransduction k) :
    ∃ r : ℕ → ℕ, Primrec r ∧ ∀ φ : PlainMSO 0 0, r φ.code = (τ.translate φ).code := by
  refine ⟨Code.close k ∘ Code.fold (Code.translateNode τ),
    (Code.close_prim k).comp (Code.fold_prim (Code.translateNode_prim τ)),?_⟩
  intro φ
  rw [Function.comp_apply,Code.pull_code]
  exact Code.close_code (τ.pull φ)

end Seese
