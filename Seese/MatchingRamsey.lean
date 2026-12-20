module

public import Seese.MatchingLiterature

/-! Section 4.1. From some matching between large subsets to arbitrary
order-preserving matchings of a fixed size on homogeneous lists. -/

@[expose] public section

namespace Seese.Match

variable {L : Type} {n N s : ℕ} {φ : GraphFormula L} {G : Graph}

/-- The product form of finite Ramsey used in the paper. -/
theorem product_ramsey (ramsey : Literature.Ramsey) (D : Type) [Finite D] [Nonempty D] (n s : ℕ) :
    ∃ (N₁ N₂ : ℕ), ∀ color : (Fin n → Fin N₁) → (Fin n → Fin N₂) → D,
      ∃ (u : Fin s → Fin N₁) (v : Fin s → Fin N₂) (d : D), StrictMono u ∧ StrictMono v ∧
        ∀ (f g : Fin n → Fin s), StrictMono f → StrictMono g →
          color (u ∘ f) (v ∘ g) = d := by
  obtain ⟨N₁,rows⟩ := ramsey.apply D n s
  obtain ⟨N₂,cols⟩ := ramsey.apply ((Fin n → Fin N₁) → D) n s
  refine ⟨N₁,N₂,?_⟩
  intro color
  obtain ⟨v,w,hv,hw⟩ := cols fun g f => color f g
  obtain ⟨u,d,hu,hd⟩ := rows w
  refine ⟨u,v,d,hu,hv,?_⟩
  intro f g hf hg
  exact (congrFun (hw g hg) (u ∘ f)).trans (hd f hf)

/-- The formula only has to be exact on the two lists. -/
def Matches (φ : GraphFormula L) (G : Graph) (u v : Fin n → G.B) : Prop :=
  ∃ w, ∀ i j, GraphFormula.eval φ G w (u i) (v j) ↔ i = j

theorem Matches.restrict {u v : Fin N → G.B} (h : Matches φ G u v)
    {f : Fin n → Fin N} (hf : Function.Injective f) : Matches φ G (u ∘ f) (v ∘ f) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,fun i j => (hw _ _).trans hf.eq_iff⟩

private theorem anti_rev : StrictAnti (@Fin.rev n) :=
  fun _ _ h => Fin.rev_lt_rev.mpr h

/-- Two uses of Erdős-Szekeres avoid a separate sorting operation on the
arbitrary enumeration of the matching. Only the threshold changes. -/
def need (n : ℕ) := (n*n)*(n*n)

private theorem increasing
    (es : Literature.ErdosSzekeres) {f : Fin (n*n) → Fin N} (hf : Function.Injective f) :
    ∃ q : Fin n → Fin (n*n), Function.Injective q ∧ StrictMono (f ∘ q) := by
  obtain ⟨q,hq,h | h⟩ := es.apply f hf
  · exact ⟨q,hq.injective,h⟩
  exact ⟨q ∘ Fin.rev,hq.injective.comp anti_rev.injective,h.comp anti_rev⟩

def Bits (φ : GraphFormula L) (G : Graph) (u v : Fin n → G.B) : Prop × Prop :=
  (Matches φ G u v,Matches φ G u (v ∘ Fin.rev))

/-- Some pair of increasing sublists has a positive bit. -/
theorem some_bit (es : Literature.ErdosSzekeres) {u v : Fin s → G.B}
    (avail : Available φ G (Set.range u) (Set.range v) (need n)) :
    ∃ f g : Fin n → Fin s, StrictMono f ∧ StrictMono g ∧
      ((Bits φ G (u ∘ f) (v ∘ g)).1 ∨ (Bits φ G (u ∘ f) (v ∘ g)).2) := by
  obtain ⟨w,x,y,hx,hy,hxu,hyv,hm⟩ := avail
  let a := fun i => Classical.choose (hxu i)
  let b := fun i => Classical.choose (hyv i)
  have ex : u ∘ a = x := funext fun i => Classical.choose_spec (hxu i)
  have ey : v ∘ b = y := funext fun i => Classical.choose_spec (hyv i)
  rw [← ex] at hx hm
  rw [← ey] at hy hm
  have ha : Function.Injective a := fun _ _ he => hx (congrArg u he)
  have hb : Function.Injective b := fun _ _ he => hy (congrArg v he)
  have h : Matches φ G (u ∘ a) (v ∘ b) := ⟨w,hm⟩
  obtain ⟨q,hq,hinc⟩ := increasing es (n := n*n) ha
  obtain ⟨e,he,hmono⟩ := es.apply (n := n) (b ∘ q) (hb.comp hq)
  have sub := h.restrict (hq.comp he.injective)
  rcases hmono with rise | fall
  · exact ⟨a ∘ q ∘ e,b ∘ q ∘ e,hinc.comp he,rise,Or.inl sub⟩
  refine ⟨a ∘ q ∘ e,b ∘ q ∘ e ∘ Fin.rev,hinc.comp he,fall.comp anti_rev,Or.inr ?_⟩
  change Matches φ G _ (fun i => v (b (q (e i.rev.rev))))
  simp only [Fin.rev_rev]
  exact sub

/-- The order on the two lists is only used to state this property. -/
def Good (φ : GraphFormula L) (G : Graph) (u v : Fin s → G.B) (n : ℕ) : Prop :=
  ∀ (f g : Fin n → Fin s), StrictMono f → StrictMono g →
    Matches φ G (u ∘ f) (v ∘ g)

theorem homogeneous (es : Literature.ErdosSzekeres) {u v : Fin s → G.B} {d : Prop × Prop}
    (hom : ∀ (f g : Fin n → Fin s), StrictMono f → StrictMono g →
      Bits φ G (u ∘ f) (v ∘ g) = d)
    (avail : Available φ G (Set.range u) (Set.range v) (need n)) :
    Good φ G u v n ∨ Good φ G u (v ∘ Fin.rev) n := by
  obtain ⟨f,g,hf,hg,hbit⟩ := some_bit es avail
  rw [hom f g hf hg] at hbit
  rcases hbit with pos | neg
  · left
    intro a b ha hb
    rw [← hom a b ha hb] at pos
    exact pos
  right
  intro a b ha hb
  have rev : StrictMono (Fin.rev ∘ b ∘ Fin.rev) :=
    anti_rev.comp (hb.comp_strictAnti anti_rev)
  rw [← hom a _ ha rev] at neg
  change Matches φ G _ (fun i => v (b i.rev.rev).rev) at neg
  simp only [Fin.rev_rev] at neg
  exact neg

/-- We ask for enough room beyond the end of the matched list to shift it
by any offset up to `extra`. -/
theorem obtain_lists
    (ramsey : Literature.Ramsey) (es : Literature.ErdosSzekeres)
    {C : Set Graph} (h : HasMatches C) :
    ∃ (L : Type) (_ : Finite L) (φ : GraphFormula L), ∀ n : ℕ, 0 < n → ∀ extra : ℕ,
      ∃ G ∈ C, ∃ s : ℕ, n + extra ≤ s ∧ ∃ u v : Fin s → G.B,
        Function.Injective u ∧ Function.Injective v ∧ Good φ G u v n := by
  obtain ⟨A,hA,ψ,t,h⟩ := h
  refine ⟨A,hA,ψ,?_⟩
  intro k hk extra
  let m := max (k+extra) (t (need k))
  obtain ⟨a,b,ram⟩ := product_ramsey ramsey (Prop × Prop) k m
  obtain ⟨H,hH,P,Q,_,hp,hq,property⟩ := h (max a b)
  obtain ⟨p,hp',memP⟩ := hp.mono (le_max_left a b)
  obtain ⟨q,hq',memQ⟩ := hq.mono (le_max_right a b)
  obtain ⟨f,g,d,hf,hg,hom⟩ := ram (fun r c => Bits ψ H (p ∘ r) (q ∘ c))
  let u := p ∘ f
  let v := q ∘ g
  have hu : Function.Injective u := hp'.comp hf.injective
  have hv : Function.Injective v := hq'.comp hg.injective
  have size_u : AtLeast (Set.range u) m := ⟨u,hu,fun i => ⟨i,rfl⟩⟩
  have size_v : AtLeast (Set.range v) m := ⟨v,hv,fun i => ⟨i,rfl⟩⟩
  have need_pos : 0 < need k := Nat.mul_pos (Nat.mul_pos hk hk) (Nat.mul_pos hk hk)
  have hm : t (need k) ≤ m := le_max_right _ _
  have avail := property (need k) need_pos (Set.range u)
    (by rintro _ ⟨i,rfl⟩; exact memP _) (Set.range v)
    (by rintro _ ⟨i,rfl⟩; exact memQ _) (size_u.mono hm) (size_v.mono hm)
  refine ⟨H,hH,m,le_max_left _ _,u,?_⟩
  rcases homogeneous es (d := d) hom avail with pos | neg
  · exact ⟨v,hu,hv,pos⟩
  exact ⟨v ∘ Fin.rev,hu,hv.comp anti_rev.injective,neg⟩

end Seese.Match
