module

public import Seese.RankPalette
public import Seese.RankSplit

/-! Construction of a clique expression along a bounded cut-rank splitting.
    A palette encodes the neighborhoods outside the current vertex set. -/

@[expose] public section

namespace Seese.Graph

variable {G : Graph} {A B S : Set G.B} {k K : ℕ}

def Traces {I : Type} (G : Graph) (S : Set G.B) (f : G.B → I) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, f x = f y ↔ ∀ z ∉ S, G.E x z ↔ G.E y z

/-- At most k binary coordinates suffice to describe the outside
    neighborhood. Use one fixed representative for each neighborhood. -/
theorem trace_codes (ne : S.Nonempty) (bound : G.cut S ≤ k) :
    ∃ c : G.B → Binary.Vec k, G.Traces S c := by
  classical
  have : Nonempty S := ne.to_subtype
  obtain ⟨f,g,fg⟩ := Binary.factors_rank G.E S (Set.univ \ S)
  let trace (x : G.B) := fun z : {z // z ∉ S} => G.E x z.val
  let row : S → ({z // z ∉ S} → Prop) := fun x => trace x.val
  let rep (x : G.B) : S := Function.invFun row (trace x)
  have same (x : G.B) (hx : x ∈ S) : trace (rep x).val = trace x :=
    Function.invFun_eq (f := row) ⟨⟨x,hx⟩,rfl⟩
  let embed (u : Binary.Vec (G.cut S)) (j : Fin k) :=
    if hj : j.val < G.cut S then u ⟨j.val,hj⟩ else False
  have inj : Function.Injective embed := by
    intro x y he
    funext j
    simpa [embed,j.isLt] using congrFun he (Fin.castLE bound j)
  refine ⟨fun x => embed (f (rep x).val),?_⟩
  intro x hx y hy
  constructor
  · intro eq z hz
    have hz' : z ∈ Set.univ \ S := ⟨Set.mem_univ _, hz⟩
    have xz : G.E (rep x).val z ↔ G.E x z := Iff.of_eq (congrFun (same x hx) ⟨z,hz⟩)
    have yz : G.E (rep y).val z ↔ G.E y z := Iff.of_eq (congrFun (same y hy) ⟨z,hz⟩)
    rw [← xz, ← yz, fg _ (rep x).property z hz', fg _ (rep y).property z hz', inj eq]
  · intro agree
    have eq : trace x = trace y :=
      funext fun z => propext (agree z.val z.property)
    show embed (f (rep x).val) = embed (f (rep y).val)
    rw [show rep x = rep y from congrArg (Function.invFun row) eq]

/-- Edges of the induced graph on S, with the original vertex names. -/
def induced (G : Graph) (S : Set G.B) (x y : G.B) : Prop := x ∈ S ∧ y ∈ S ∧ G.E x y

/-- Once both child graphs have been constructed on disjoint palettes,
    the cross edges are exactly the joins of the corresponding labels. -/
theorem add_cross {f : G.B → Fin K}
    (dj : Disjoint A B) (left : G.Traces A f) (right : G.Traces B f)
    (apart : ∀ x ∈ A, ∀ y ∈ B, f x ≠ f y)
    (base : Expression K (A ∪ B) f (fun x y => G.induced A x y ∨ G.induced B x y)) :
    Expression K (A ∪ B) f (G.induced (A ∪ B)) := by
  let cross (i j : Fin K) := ∃ x ∈ A, ∃ y ∈ B, f x = i ∧ f y = j ∧ G.E x y
  have diff : ∀ i j, cross i j → i ≠ j := by
    rintro _ _ ⟨x,hx,y,hy,rfl,rfl,_⟩
    exact apart x hx y hy
  have sound (x) (hx : x ∈ A ∪ B) (y) (hy : y ∈ A ∪ B) (p : cross (f x) (f y)) :
      G.E x y := by
    obtain ⟨u,hu,v,hv,xu,yv,uv⟩ := p
    have xa := hx.resolve_right (fun xb => apart u hu x xb xu)
    have yb := hy.resolve_left (fun ya => apart y ya v hv yv.symm)
    have xv := (left u hu x xa |>.mp xu v (Set.disjoint_right.mp dj hv)).mp uv
    exact G.symm ((right v hv y yb |>.mp yv x (Set.disjoint_left.mp dj xa)).mp (G.symm xv))
  convert base.joinAll cross diff using 1
  funext x y
  apply propext
  constructor
  · rintro ⟨xa | xb, ya | yb, edge⟩
    · exact .inl (.inl ⟨xa,ya,edge⟩)
    · exact .inr ⟨.inl xa,.inr yb,.inl ⟨x,xa,y,yb,rfl,rfl,edge⟩⟩
    · exact .inr ⟨.inr xb,.inl ya,.inr ⟨y,ya,x,xb,rfl,rfl,G.symm edge⟩⟩
    · exact .inl (.inr ⟨xb,yb,edge⟩)
  · rintro ((⟨xa,ya,edge⟩ | ⟨xb,yb,edge⟩) | ⟨hx,hy,xy | yx⟩)
    · exact ⟨.inl xa,.inl ya,edge⟩
    · exact ⟨.inr xb,.inr yb,edge⟩
    · exact ⟨hx,hy,sound x hx y hy xy⟩
    · exact ⟨hx,hy,G.symm (sound y hy x hx yx)⟩


/-- The palette with index i is used on the completed graph. -/
def Built (G : Graph) (S : Set G.B) (tag : Fin 3 × Binary.Vec k → Fin K) (i : Fin 3) : Prop :=
  ∃ f, Expression K S f (G.induced S) ∧ G.Traces S f ∧
    ∀ x ∈ S, ∃ d, f x = tag (i,d)

variable {tag : Fin 3 × Binary.Vec k → Fin K} {i j l : Fin 3}

theorem Built.merge (a : G.Built A tag j) (b : G.Built B tag l)
    (dj : Disjoint A B) (inj : Function.Injective tag)
    (ij : i ≠ j) (jl : j ≠ l) (li : l ≠ i)
    {c : G.B → Binary.Vec k} (code : G.Traces (A ∪ B) c) : G.Built (A ∪ B) tag i := by
  classical
  obtain ⟨f,ef,tf,mf⟩ := a
  obtain ⟨g,eg,tg,mg⟩ := b
  let u := fun x => if x ∈ A then f x else g x
  have au (x) (hx : x ∈ A) : u x = f x := by simp [u,hx]
  have bu (x) (hx : x ∈ B) : u x = g x := by simp [u, Set.disjoint_right.mp dj hx]
  have left : G.Traces A u := by
    intro x hx y hy
    rw [au _ hx, au _ hy]
    exact tf x hx y hy
  have right : G.Traces B u := by
    intro x hx y hy
    rw [bu _ hx, bu _ hy]
    exact tg x hx y hy
  have apart (x) (hx : x ∈ A) (y) (hy : y ∈ B) : u x ≠ u y := by
    obtain ⟨d,hx'⟩ := mf _ hx
    obtain ⟨e,hy'⟩ := mg _ hy
    rw [au _ hx, bu _ hy,hx',hy']
    exact fun eq => jl (congrArg Prod.fst (inj eq))
  have joined := add_cross dj left right apart (.union dj ef eg u au bu)
  let t (x : G.B) := tag (i,c x)
  have uniform (x) (hx : x ∈ A ∪ B) (y) (hy : y ∈ A ∪ B) (eq : u x = u y) : t x = t y := by
    have same : c x = c y := by
      apply (code x hx y hy).mpr
      intro z hz
      rcases hx with xa | xb
      · have ya := hy.resolve_right (fun yb => apart x xa y yb eq)
        exact (left x xa y ya).mp eq z (fun a => hz (Or.inl a))
      have yb := hy.resolve_left (fun ya => apart y ya x xb eq.symm)
      exact (right x xb y yb).mp eq z (fun b => hz (Or.inr b))
    exact congrArg (fun d => tag (i,d)) same
  have fresh (x) (hx : x ∈ A ∪ B) (y) (_ : y ∈ A ∪ B) : u x ≠ t y := by
    rcases hx with xa | xb
    · obtain ⟨d,hx'⟩ := mf x xa
      rw [au _ xa,hx']
      exact fun he => ij (congrArg Prod.fst (inj he.symm))
    obtain ⟨d,hx'⟩ := mg x xb
    rw [bu _ xb,hx']
    exact fun he => li (congrArg Prod.fst (inj he))
  obtain ⟨w,ew,hw⟩ := joined.move t uniform fresh
  refine ⟨w,ew,?_,fun x hx => ⟨c x,hw x hx⟩⟩
  intro x hx y hy
  rw [hw x hx,hw y hy,← code x hx y hy]
  exact ⟨fun he => congrArg Prod.snd (inj he), fun he => congrArg (fun d => tag (i,d)) he⟩

theorem built_of_no_well_linked (pos : 0 < k) (inj : Function.Injective tag)
    (no : ∀ W, W.ncard = k → ¬ G.WellLinked W)
    (ne : S.Nonempty) (bound : G.cut S ≤ k)
    (ij : i ≠ j) (jl : j ≠ l) (li : l ≠ i) : G.Built S tag i := by
  induction S using (measure Set.ncard).wf.induction generalizing i j l with
  | h S ih =>
    obtain ⟨c,hc⟩ := trace_codes ne bound
    by_cases small : S.Subsingleton
    · obtain ⟨x,hx⟩ := ne
      have eq := small.eq_singleton_of_mem hx
      subst S
      have empty : G.induced {x} = (fun _ _ => False) := by
        funext a b
        apply propext
        simp only [induced,Set.mem_singleton_iff]
        have := G.loopless x
        grind
      refine ⟨fun _ => tag (i,c x),?_,?_,fun _ _ => ⟨c x,rfl⟩⟩
      · rw [empty]
        exact .leaf _ _
      intro a ha b hb
      rw [small ha hb]
      simp
    obtain ⟨A,B,eq,dj,na,nb,ba,bb⟩ := cut_split bound pos small no
    have ls : A ⊂ S := by
      obtain ⟨y,hy⟩ := nb
      rw [← eq]
      exact (Set.ssubset_iff_of_subset Set.subset_union_left).mpr
        ⟨y,Or.inr hy,Set.disjoint_right.mp dj hy⟩
    have rs : B ⊂ S := by
      obtain ⟨x,hx⟩ := na
      rw [← eq]
      exact (Set.ssubset_iff_of_subset Set.subset_union_right).mpr
        ⟨x,Or.inl hx,Set.disjoint_left.mp dj hx⟩
    have left := ih A (Set.ncard_lt_ncard ls) na ba jl li ij
    have right := ih B (Set.ncard_lt_ncard rs) nb bb li ij jl
    rw [← eq] at hc ⊢
    exact left.merge right dj inj ij jl li hc

end Seese.Graph
