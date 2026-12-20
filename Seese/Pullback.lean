module

public import Seese.Graph
public import Seese.PlainMSO

/-! Composition for the actual matrix transductions of Section 6.
    Relativize element quantifiers to the row domain and restrict each
    occurrence of the binary predicate to the indicated columns. -/

@[expose] public section

namespace Seese

namespace PlainMSO

def pull {m n : ℕ} {U L : Type} (φ : PlainMSO m n) (f : Fin m → U)
    (g : Fin n → L) (dom col : L) : MSO U L :=
  match φ with
  | .eq x y => .eq (f x) (f y)
  | .col x => .mem (f x) col
  | .entry x y => .conj (.entry (f x) (f y)) (.mem (f y) col)
  | .mem x c => .mem (f x) (g c)
  | .neg ψ => .neg (ψ.pull f g dom col)
  | .conj ψ θ => .conj (ψ.pull f g dom col) (θ.pull f g dom col)
  | .ex ψ => .ex (.conj (.mem none dom)
      (ψ.pull (prepend none (some ∘ f)) g dom col))
  | .exSet ψ => .exSet (ψ.pull f (prepend none (some ∘ g)) (some dom) (some col))

theorem pull_iff {m n : ℕ} {U L : Type} (φ : PlainMSO m n) (f : Fin m → U)
    (g : Fin n → L) (dom col : L) (G : Graph) (X V : Set G.B)
    (v : U → G.B) (s : L → Set G.B)
    (w : Fin m → (G.matrix X V).B) (t : Fin n → Set (G.matrix X V).B)
    (hd : s dom = X ∪ V) (hc : s col = V)
    (hv : ∀ i, v (f i) = (w i).val) (hs : ∀ j (y : (G.matrix X V).B), y.val ∈ s (g j) ↔ y ∈ t j) :
    (φ.pull f g dom col).holds G.asMatrix v s ↔ φ.holds (G.matrix X V) w t := by
  induction φ generalizing U L with
  | eq x y =>
    change v (f x) = v (f y) ↔ w x = w y
    rw [hv,hv]
    exact Subtype.val_inj
  | col x =>
    change v (f x) ∈ s col ↔ (w x).val ∈ V
    rw [hv,hc]
  | entry x y =>
    change G.E (v (f x)) (v (f y)) ∧ v (f y) ∈ s col ↔ _
    rw [hv,hv,hc]
    rfl
  | mem x j =>
    change v (f x) ∈ s (g j) ↔ _
    rw [hv]
    exact hs j _
  | neg _ ih => exact not_congr (ih _ _ _ _ _ _ _ _ hd hc hv hs)
  | conj _ _ ih ih' =>
    exact and_congr (ih _ _ _ _ _ _ _ _ hd hc hv hs)
      (ih' _ _ _ _ _ _ _ _ hd hc hv hs)
  | ex ψ ih =>
    simp only [pull, MSO.holds, PlainMSO.holds]
    have step (x : (G.matrix X V).B) :=
      ih (prepend none (some ∘ f)) g dom col (bindOne x.val v) s (prepend x w) t hd hc
        (by intro i; cases i using Fin.cases with
            | zero => rfl
            | succ i => simpa [prepend,bindOne] using hv i) hs
    constructor
    · rintro ⟨x,hx,h⟩
      change x ∈ s dom at hx
      rw [hd] at hx
      exact ⟨⟨x,hx⟩, (step ⟨x,hx⟩).mp h⟩
    · rintro ⟨x,hx⟩
      exact ⟨x.val, show x.val ∈ s dom from hd.symm ▸ x.property, (step x).mpr hx⟩
  | exSet ψ ih =>
    simp only [pull, MSO.holds, PlainMSO.holds]
    have step (A : Set G.B) (B : Set (G.matrix X V).B)
        (eq : ∀ x : (G.matrix X V).B, x.val ∈ A ↔ x ∈ B) :=
      ih f (prepend none (some ∘ g)) (some dom) (some col) v (bindOne A s) w
        (prepend B t) hd hc hv (by
          intro j x
          cases j using Fin.cases with
          | zero => exact eq x
          | succ j => simpa [prepend,bindOne] using hs j x)
    constructor
    · rintro ⟨A,hA⟩
      exact ⟨{x | x.val ∈ A}, (step A _ (fun x => Iff.rfl)).mp hA⟩
    · rintro ⟨B,hB⟩
      refine ⟨Subtype.val '' B, (step _ B ?_).mpr hB⟩
      intro x
      exact ⟨fun ⟨y,hy,h⟩ => Subtype.ext h ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩


abbrev Tags (n : ℕ) := Option (Option (Fin n))

def graphMarks {n : ℕ} (G : Graph) (X V : Set G.B)
    (s : Fin n → Set (G.matrix X V).B) : Tags n → Set G.B :=
  bindOne (X ∪ V) (bindOne V (fun i => Subtype.val '' (s i)))

/-- Pull a binary relation back and insist that its arguments belong to the matrix. -/
def graphPair {n : ℕ} (φ : PlainMSO 2 n) : GraphFormula (Tags n) :=
  .conj (.mem false none) (.conj (.mem true none)
    (φ.pull (fun j => if j = 0 then false else true) (fun i => some (some i)) none (some none)))

theorem graphPair_eval {n : ℕ} (φ : PlainMSO 2 n) (G : Graph) (X V : Set G.B)
    (s : Fin n → Set (G.matrix X V).B) (x y : (G.matrix X V).B) :
    GraphFormula.eval φ.graphPair G (graphMarks G X V s) x.val y.val ↔
      φ.holds (G.matrix X V) (fun j => if j = 0 then x else y) s := by
  let v : Bool → G.B := fun b => if b then y.val else x.val
  have e := φ.pull_iff (fun j => if j = 0 then false else true)
    (fun i => some (some i)) none (some none) G X V v (graphMarks G X V s)
    (fun j => if j = 0 then x else y) s rfl rfl
    (by intro j; split <;> rfl)
    (fun _ z => ⟨fun ⟨u,h,he⟩ => Subtype.ext he ▸ h, fun h => ⟨z,h,rfl⟩⟩)
  exact ⟨fun h => e.mp h.2.2, fun h => ⟨x.property,y.property,e.mpr h⟩⟩

end PlainMSO

/-- A graph class can interpret every matrix in this family, even if it
    also interprets matrices outside the family. -/
def FromGraphs (C : Set Graph) (A : Set RowMatrix) : Prop :=
  ∀ M ∈ A, ∃ G ∈ C, ∃ X V : Set G.B, M = G.matrix X V

theorem FromGraphs.universal {C : Set Graph} {A : Set RowMatrix} (h : FromGraphs C A)
    (indep : ¬ MonadicallyDependent A) : GraphUniversal C := by
  obtain ⟨k,φ,hφ⟩ := Classical.not_not.mp indep
  refine ⟨PlainMSO.Tags k, inferInstance, (φ.toPlain id id).graphPair, ?_⟩
  intro n E irr sym
  obtain ⟨M, hm, s, f, inj, eq⟩ := hφ n E irr sym
  obtain ⟨G,hG,X,V,rfl⟩ := h M hm
  refine ⟨G,hG,PlainMSO.graphMarks G X V s, fun i => (f i).val,
    fun _ _ he => inj (Subtype.ext he), ?_⟩
  intro i j
  rw [PlainMSO.graphPair_eval _ _ _ _ _ (f i) (f j), FO.toPlain_holds]
  have slots : (fun z : Fin 2 => if z = 0 then f i else f j) =
      prepend (f i) (prepend (f j) Fin.elim0) := by
    funext z
    cases z using Fin.cases with
    | zero => rfl
    | succ y =>
      cases y using Fin.cases with
      | zero => rfl
      | succ w => exact Fin.elim0 w
  rw [slots]
  exact eq i j

end Seese
