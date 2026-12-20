module

public import Seese.CountingQuantifiers

/-! Pull a formula over the intermediate graph back to the original graph.
A vertex has one copy index. A set has one part in each copy. -/

@[expose] public section

namespace Seese.Copy

variable {V S W T L : Type} {q : Bool} {c : ℕ}

namespace Form

/-- All the sets for the new variable must lie in the intermediate domain. -/
noncomputable def within (d : Fin c → S) : Form q V (Fin c ⊕ S) :=
  every fun i => .neg (.ex (.conj (.mem none (.inl i)) (.neg (.mem none (.inr (d i))))))

theorem within_eval (d : Fin c → S) (G : Graph) (v : V → G.B)
    (s : S → Set G.B) (w : Fin c → Set G.B) :
    (within (q := q) d).eval G v (Sum.elim w s) ↔ ∀ i, w i ⊆ s (d i) := by
  simp [within,every_eval,eval,bindOne,Set.subset_def]

/-- Pullback under an injective representation of the intermediate graph.
The original marks, intermediate domain and marks on the intermediate
graph are all named in the current set context. -/
noncomputable def pull {V S W T : Type} (φ : Form q W T)
    (edge : Fin c → Fin c → Form q Bool L) (l : L → S) (d : Fin c → S)
    (i : W → Fin c) (a : W → V) (b : T → Fin c → S) : Form q V S :=
  match φ with
  | .eq x y => .conj (test (i x = i y)) (.eq (a x) (a y))
  | .edge x y => (edge (i x) (i y)).rename (fun z => if z then a y else a x) l
  | .mem x z => .mem (a x) (b z (i x))
  | .res h z p r => count h (b z) p r
  | .neg ψ => .neg (ψ.pull edge l d i a b)
  | .conj ψ θ => .conj (ψ.pull edge l d i a b) (θ.pull edge l d i a b)
  | .ex ψ => anyOf fun j => .ex (.conj (.mem none (d j))
      (ψ.pull edge l d (bindOne j i) (bindOne none (some ∘ a)) b))
  | .exSet ψ => exSets c (.conj (within d)
      (ψ.pull edge (Sum.inr ∘ l) (Sum.inr ∘ d) i a
        (bindOne Sum.inl (fun j => Sum.inr ∘ b j))))
  | .rename ψ u w => ψ.pull edge l d (i ∘ u) (a ∘ u) (b ∘ w)

variable {G H : Graph} {f : H.B → Fin c × G.B}

theorem pull_eval (φ : Form q W T) (edge : Fin c → Fin c → Form q Bool L)
    (l : L → S) (d : Fin c → S) (i : W → Fin c) (a : W → V) (b : T → Fin c → S)
    (v : V → G.B) (s : S → Set G.B) (w : W → H.B) (t : T → Set H.B)
    (inj : Function.Injective f)
    (he : ∀ x y, H.E x y ↔ (edge (f x).1 (f y).1).eval G
      (fun z => if z then (f y).2 else (f x).2) (s ∘ l))
    (hd : ∀ j, s (d j) = part f Set.univ j)
    (hv : ∀ x, f (w x) = (i x,v (a x))) (hs : ∀ z j, s (b z j) = part f (t z) j) :
    (φ.pull edge l d i a b).eval G v s ↔ φ.eval H w t := by
  induction φ generalizing V S with
  | eq x y =>
    simp only [pull,eval,test_eval]
    rw [← inj.eq_iff,hv,hv,Prod.mk.injEq]
  | edge x y =>
    have e := he (w x) (w y)
    rw [hv,hv] at e
    have slots : v ∘ (fun z : Bool => if z then a y else a x) =
        (fun z : Bool => if z then v (a y) else v (a x)) := by
      funext z
      cases z <;> rfl
    simp only [pull,eval,slots]
    exact e.symm
  | mem x z =>
    have h := part_mem inj (t z) (w x)
    rw [hv] at h
    simp only [pull,eval,hs]
    exact h
  | res h z p r =>
    simp only [pull,count_eval,hs,part_card inj,eval]
  | neg _ ih => exact not_congr (ih _ _ _ _ _ _ _ _ _ he hd hv hs)
  | conj _ _ ih ih' =>
    exact and_congr (ih _ _ _ _ _ _ _ _ _ he hd hv hs) (ih' _ _ _ _ _ _ _ _ _ he hd hv hs)
  | rename _ u u' ih =>
    exact ih l d (i ∘ u) (a ∘ u) (b ∘ u') v s (w ∘ u) (t ∘ u') he hd
      (fun x => hv _) (fun z => hs _)
  | ex ψ ih =>
    simp only [pull,anyOf_eval,eval,bindOne,hd]
    have step (z : H.B) (j : Fin c) (x : G.B) (e : f z = (j,x)) :=
      ih l d (bindOne j i) (bindOne none (some ∘ a)) b (bindOne x v) s (bindOne z w) t
        he hd (by intro y; cases y with
                | none => exact e
                | some y => exact hv y) hs
    constructor
    · rintro ⟨j,x,⟨z,_,e⟩,h⟩
      exact ⟨z,(step z j x e).mp h⟩
    · rintro ⟨z,h⟩
      exact ⟨(f z).1,(f z).2,⟨z,Set.mem_univ _,rfl⟩,(step z _ _ rfl).mpr h⟩
  | exSet ψ ih =>
    simp only [pull,exSets_eval,eval,within_eval,hd]
    have step (U : Set H.B) (u : Fin c → Set G.B) (hu : ∀ j, u j = part f U j) :=
      ih (Sum.inr ∘ l) (Sum.inr ∘ d) i a (bindOne Sum.inl (fun j => Sum.inr ∘ b j))
        v (Sum.elim u s) w (bindOne U t) he hd hv (by
          intro z j
          cases z with
          | none => exact hu j
          | some z => exact hs z j)
    constructor
    · rintro ⟨u,sub,h⟩
      let U := {z | (f z).2 ∈ u (f z).1}
      refine ⟨U,(step U u ?_).mp h⟩
      intro j
      ext x
      constructor
      · intro hx
        obtain ⟨z,_,e⟩ := sub j hx
        refine ⟨z,?_,e⟩
        change (f z).2 ∈ u (f z).1
        rw [e]
        exact hx
      · rintro ⟨z,hz,e⟩
        change (f z).2 ∈ u (f z).1 at hz
        rw [e] at hz
        exact hz
    · rintro ⟨U,h⟩
      refine ⟨part f U,?_,(step U _ (fun _ => rfl)).mpr h⟩
      rintro j x ⟨z,_,e⟩
      exact ⟨z,Set.mem_univ _,e⟩

end Form
end Seese.Copy
