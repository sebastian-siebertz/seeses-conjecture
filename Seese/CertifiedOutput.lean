module

public import Seese.CertificateFormula
public import Seese.BigBackward

/-! Section 9. Two additional marks select the output vertices and the
witnessing path in an intermediate graph. On failure the domain is empty.
We impose no validity condition on any of the marks. -/

@[expose] public section

namespace Seese.BigTransduction

open GraphTransduction Certificate

variable {k : ℕ}

def finalDomain (τ : BigTransduction k) : PlainMSO 1 (k+2) :=
  .conj (τ.domain.reindex id (mark 2)) (.conj (.mem 0 (free k (0 : Fin 2)))
    (τ.small.pull checkPath))

theorem finalDomain_iff (τ : BigTransduction k) (G : BigGraph)
    (u : Fin (k+2) → Set G.B) (x : G.B) :
    (finalDomain τ).selectsBig G u x ↔ τ.domain.selectsBig G (u ∘ mark 2) x ∧
      x ∈ u (free k (0 : Fin 2)) ∧ (τ.small.pull checkPath).selectsBig G u x := by
  unfold PlainMSO.selectsBig finalDomain
  rw [PlainMSO.holdsBig,PlainMSO.reindex_holdsBig]
  exact Iff.rfl

def certified (τ : BigTransduction k) : BigTransduction (k+2) where
  domain := τ.finalDomain
  edge := τ.edge.reindex id (mark 2)
  symm := by
    intro G u x y hx hy he
    have e (x y : G.B) :
        (τ.edge.reindex id (mark 2)).joinsBig G u x y ↔
          τ.edge.joinsBig G (u ∘ mark 2) x y := τ.edge.reindex_holdsBig _ _ _ _ _
    exact (e _ _).mpr (τ.symm G _ x y ((τ.finalDomain_iff G u x).mp hx).1
      ((τ.finalDomain_iff G u y).mp hy).1 ((e _ _).mp he))
  loopless := by
    intro G u x hx he
    exact τ.loopless G _ x ((τ.finalDomain_iff G u x).mp hx).1
      ((τ.edge.reindex_holdsBig _ _ _ _ _).mp he)

variable {τ : BigTransduction k} {G F : BigGraph} {s : Fin k → Set G.B} {f : F.B → G.B}

theorem Realizes.selected (hf : τ.Realizes G s F f)
    (u : Fin (k+2) → Set G.B) (hu : u ∘ mark 2 = s) (x : F.B) :
    τ.certified.domain.selectsBig G u (f x) ↔
      f x ∈ u (free k (0 : Fin 2)) ∧
      Cert F.E (f ⁻¹' u (free k (0 : Fin 2))) (f ⁻¹' u (free k (1 : Fin 2))) := by
  rw [certified,finalDomain_iff,hu,and_iff_right ((hf.range _).mpr ⟨x,rfl⟩)]
  exact and_congr Iff.rfl ((hf.pull_iff checkPath (fun _ : Fin 1 => x) u hu).trans
    (check_eval F _ _))

theorem certified_finite (τ : BigTransduction k) (G : BigGraph)
    (u : Fin (k+2) → Set G.B) : Finite (τ.certified.output G u).B := by
  let s := u ∘ mark (k := k) 2
  let F := τ.output G s
  let f : F.B → G.B := Subtype.val
  have hf : τ.Realizes G s F f := by
    refine ⟨Subtype.val_injective,?_,fun _ _ => Iff.rfl⟩
    intro x
    refine ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,?_⟩
    rintro ⟨z,rfl⟩
    exact z.property
  let D := f ⁻¹' u (free k (0 : Fin 2))
  let P := f ⁻¹' u (free k (1 : Fin 2))
  suffices Set.Finite {x | τ.certified.domain.selectsBig G u x} from this
  by_cases valid : Cert F.E D P
  · refine ((valid.finite F.symm F.loopless).image f).subset ?_
    intro x hx
    obtain ⟨z,rfl⟩ := (hf.range x).mp ((τ.finalDomain_iff G u x).mp hx).1
    exact ⟨z,((hf.selected u rfl z).mp hx).1,rfl⟩
  · refine Set.finite_empty.subset ?_
    intro x hx
    obtain ⟨z,rfl⟩ := (hf.range x).mp ((τ.finalDomain_iff G u x).mp hx).1
    exact (valid ((hf.selected u rfl z).mp hx).2).elim


/-- The extra sets are interpreted in the image of f. -/
theorem Realizes.induced (hf : τ.Realizes G s F f)
    {D P : Set F.B} (valid : Cert F.E D P) (H : Graph)
    (e : H.B ≃ ↥D) (he : ∀ x y, H.E x y ↔ F.E (e x).val (e y).val) :
    ∃ u, τ.certified.Produces G u H := by
  let u := prepend (f '' D) (prepend (f '' P) s)
  have hu : u ∘ mark (k := k) 2 = s := by
    funext i
    have eq : mark 2 i = i.succ.succ := Fin.ext (by simp [mark]; omega)
    simp [eq,u,prepend]
  have first : u (free k (0 : Fin 2)) = f '' D := rfl
  have second : u (free k (1 : Fin 2)) = f '' P := rfl
  have selected (x : F.B) : τ.certified.domain.selectsBig G u (f x) ↔ x ∈ D := by
    rw [hf.selected u hu x,first,second,Set.preimage_image_eq _ hf.inj,
      Set.preimage_image_eq _ hf.inj,and_iff_left valid]
    exact ⟨fun ⟨z,hz,eq⟩ => hf.inj eq ▸ hz, fun hx => ⟨x,hx,rfl⟩⟩
  let j : ↥D → (τ.certified.output G u).B :=
    fun z => ⟨f z.val,(selected z.val).mpr z.property⟩
  have bij : Function.Bijective j := by
    constructor
    · intro x y heq
      exact Subtype.ext (hf.inj (congrArg Subtype.val heq))
    · intro y
      have hy := ((τ.finalDomain_iff G u y.val).mp y.property).1
      rw [hu] at hy
      obtain ⟨z,hz⟩ := (hf.range _).mp hy
      have sel : τ.certified.domain.selectsBig G u (f z) := hz.symm ▸ y.property
      exact ⟨⟨z,(selected z).mp sel⟩,Subtype.ext hz⟩
  refine ⟨u,e.trans (Equiv.ofBijective j bij),fun x y => ?_⟩
  refine (he x y).trans ((hf.adj _ _).symm.trans ?_)
  change τ.edge.joinsBig G s _ _ ↔
    (τ.edge.reindex id (mark 2)).joinsBig G u (f (e x).val) (f (e y).val)
  unfold PlainMSO.joinsBig
  rw [PlainMSO.reindex_holdsBig,hu,Function.comp_id]

/-- Every finite target occurs, including the empty graph. -/
theorem certified_all {C : Set BigGraph}
    (all : ∀ H : Graph, ∃ G ∈ C, ∃ s, τ.Produces G s H) :
    ∀ H : Graph, ∃ G ∈ C, ∃ u, τ.certified.Produces G u H := by
  intro H
  obtain ⟨J,D,P,valid,e,he⟩ := augment H
  obtain ⟨G,hG,s,prod⟩ := all J
  obtain ⟨f,hf⟩ := τ.realizes_of_produces G s J prod
  exact ⟨G,hG,hf.induced valid H e he⟩

end Seese.BigTransduction
