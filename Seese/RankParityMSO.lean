module

public import Seese.RankCode
public import Seese.MinorFormula

/-! A parity-MSO transduction for all vertex-minors on specified
    vertices. Eight unary marks encode the two output bits for each
    of the four possible input pairs at each vertex. -/

@[expose] public section

namespace Seese
namespace VertexCode

variable {m n k : ℕ}

def every (p : ParityMSO (m+1) n) : ParityMSO m n := .neg (.ex (.neg p))

def implies (p q : ParityMSO m n) : ParityMSO m n := .neg (.conj p (.neg q))

def equivalent (p q : ParityMSO m n) : ParityMSO m n :=
  .conj (implies p q) (implies q p)

def branch (p q r : ParityMSO m n) : ParityMSO m n :=
  .conj (implies p q) (implies (.neg p) r)

theorem every_iff (p : ParityMSO (m+1) n) (G : Graph) (D : Set G.B) (v s) :
    (every p).holds G D v s ↔ ∀ x ∈ D, p.holds G D (prepend x v) s := by
  simp [every,ParityMSO.holds]

theorem equivalent_iff (p q : ParityMSO m n) (G : Graph) (D : Set G.B) (v s) :
    (equivalent p q).holds G D v s ↔ (p.holds G D v s ↔ q.holds G D v s) := by
  simp [equivalent,implies,ParityMSO.holds,iff_iff_implies_and_implies]

theorem branch_iff (p q r : ParityMSO m n) (G : Graph) (D : Set G.B) (v s) :
    (branch p q r).holds G D v s ↔
      (p.holds G D v s → q.holds G D v s) ∧ (¬ p.holds G D v s → r.holds G D v s) := by
  simp [branch,implies,ParityMSO.holds]

/-- Quantify the neighbors in the given set and test their parity. -/
def oddNeighbors (x : Fin m) (i : Fin n) : ParityMSO m n :=
  .exSet (.conj
    (every (equivalent (.mem 0 0) (.conj (.edge x.succ 0) (.mem 0 i.succ))))
    (.neg (.even 0)))

theorem oddNeighbors_iff (x : Fin m) (i : Fin n) (G : Graph) (D : Set G.B) (v s) :
    (oddNeighbors x i).holds G D v s ↔ imageBit G.E D (fun z => z ∈ s i) (v x) := by
  unfold oddNeighbors
  simp only [ParityMSO.holds,every_iff,equivalent_iff,prepend,Fin.cases_zero,
    Fin.cases_succ]
  constructor
  · rintro ⟨U,hu,hodd⟩
    have eq : D ∩ U = {y | y ∈ D ∧ G.E (v x) y ∧ y ∈ s i} := by
      ext y
      exact and_congr_right (fun hy => hu y hy)
    rw [eq] at hodd
    exact hodd
  · intro h
    refine ⟨{y | G.E (v x) y ∧ y ∈ s i},fun _ _ => Iff.rfl,?_⟩
    exact h

def validFormula (m : ℕ) (u w : Fin n) : ParityMSO m n :=
  every (equivalent (.mem 0 w) (oddNeighbors 0 u))

theorem validFormula_iff (u w : Fin n) (G : Graph) (D : Set G.B) (v : Fin m → G.B) (s) :
    (validFormula m u w).holds G D v s ↔
      Valid G.E D (fun z => (z ∈ s u,z ∈ s w)) := by
  rw [validFormula,every_iff]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  rw [equivalent_iff, oddNeighbors_iff]
  rfl

abbrev Slots := Bool × Bool × Bool

def bit (first : Bool) (a : Bits) : Prop := if first then a.1 else a.2

def table {B : Type} (e : Slots ≃ Fin k) (t : B → Bits → Bits) (i : Fin k) : Set B :=
  {z | bit (e.symm i).1 (t z ((e.symm i).2.1 = true, (e.symm i).2.2 = true))}

/-- The two most recently quantified sets give the pair of input bits.
    Read the requested output bit from the corresponding unary mark. -/
def output (e : Slots ≃ Fin k) (first : Bool) (x : Fin m) : ParityMSO m (k+2) :=
  let mark (a b : Bool) : ParityMSO m (k+2) := .mem x (e (first,a,b)).succ.succ
  branch (.mem x 1)
    (branch (.mem x 0) (mark true true) (mark true false))
    (branch (.mem x 0) (mark false true) (mark false false))

theorem output_iff (e : Slots ≃ Fin k) (first : Bool) (x : Fin m)
    (G : Graph) (D : Set G.B) (v) (t : G.B → Bits → Bits) (U W : Set G.B) :
    (output e first x).holds G D v (prepend W (prepend U (table e t))) ↔
      bit first (t (v x) (v x ∈ U,v x ∈ W)) := by
  simp only [output,branch_iff,ParityMSO.holds]
  change ((v x ∈ U → (v x ∈ W → v x ∈ table e t (e (first,true,true))) ∧
        (v x ∉ W → v x ∈ table e t (e (first,true,false)))) ∧
      (v x ∉ U → (v x ∈ W → v x ∈ table e t (e (first,false,true))) ∧
        (v x ∉ W → v x ∈ table e t (e (first,false,false))))) ↔ _
  by_cases hu : v x ∈ U <;> by_cases hw : v x ∈ W <;> simp [hu,hw,table]

def edgeFormula (e : Slots ≃ Fin k) : ParityMSO 2 k :=
  .exSet (.exSet (.conj (validFormula 2 1 0)
    (.conj (every (equivalent (output e true 0) (.eq 0 2))) (output e false 0))))

theorem edgeFormula_iff (e : Slots ≃ Fin k) (G : Graph) (D : Set G.B)
    (t : G.B → Bits → Bits) (x y : G.B) :
    (edgeFormula e).holds G D (fun i => if i = 0 then x else y) (table e t) ↔
      Entry G.E D t x y := by
  simp only [edgeFormula,ParityMSO.holds,validFormula_iff,every_iff,
    equivalent_iff,output_iff]
  constructor
  · rintro ⟨U,W,h⟩
    exact ⟨fun z => (z ∈ U,z ∈ W),h⟩
  · rintro ⟨a,h⟩
    exact ⟨{z | (a z).1},{z | (a z).2},h⟩

end VertexCode

/-- The vertex-minor transduction on specified surviving vertices, as
    used in the theorem of Courcelle and Oum. -/
theorem courcelleOum : Literature.CourcelleOum := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin VertexCode.Slots
  refine ⟨k,VertexCode.edgeFormula e,?_⟩
  rintro G D B E ⟨sub,R,loc,edge⟩
  obtain ⟨t,recover⟩ := VertexCode.entry_iff loc
  refine ⟨VertexCode.table e t,?_⟩
  intro x hx y hy
  exact (VertexCode.edgeFormula_iff e G D t x y).trans
    ((recover x (sub hx) y (sub hy)).trans (edge x hx y hy).symm)

end Seese
