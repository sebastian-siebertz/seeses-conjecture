module

public import Seese.GraphLists
public import Seese.GraphPaths
public import Seese.RankBridge
public import Seese.RankPairs
public import Seese.Grid
public import Seese.MatchingMatrix
public import Seese.ExtendOrder
public import Seese.Separator
public import Seese.OrderedMinor
public import Seese.CliqueWidth

/-! The two matching constructions and the proof of Theorem 1.
    We first fix one formula for paths. If this fails for some matching size,
    we fix that size and obtain a new formula from the separator argument.
    Neither formula depends on the eventual size of the grid. -/

@[expose] public section

namespace Seese
namespace FiniteMain

variable {C : Set Graph} {G : Graph} {P Q X Y V : Set G.B}
    {L : Type} {n c k : ℕ}

/-- The family contains both orientations of every bridge used below. -/
def Matrices (C : Set Graph) : Set RowMatrix :=
  {M | (∃ G ∈ C, ∃ X V : Set G.B, M = G.matrix X V) ∧ ∃ r, M.ActivationOrder r}

def Pair (G : Graph) (P Q : Set G.B) : Prop :=
  Disjoint P Q ∧ G.WellLinked (P ∪ Q) ∧ G.Homogeneous (P ∪ Q)

theorem Pair.shrink (h : Pair G P Q) (hx : X ⊆ P) (hy : Y ⊆ Q) : Pair G X Y := by
  have sub : X ∪ Y ⊆ P ∪ Q := Set.union_subset_union hx hy
  exact ⟨h.1.mono hx hy, h.2.1.mono sub,
    fun x mx y my ne u mu v mv ne' =>
      h.2.2 x (sub mx) y (sub my) ne u (sub mu) v (sub mv) ne'⟩

/-- A fixed formula for paths in the auxiliary graph. -/
def pathFormula (σ : PlainScheme n c k) :=
  GraphPaths.reach (GraphPaths.edge σ.lists σ.lists)

/-- Try the path formula simultaneously on every large enough pair.
    The alternative fixes h before choosing any new pairs. -/
theorem first_try
    (ramsey : Literature.Ramsey) (wl : Literature.WellLinkedCriterion)
    (big : UnboundedCliqueWidth C) [Finite L] (φ : GraphFormula L) :
    HasMatches C ∨
    ∃ h : ℕ, 0 < h ∧ ∀ t, ∃ G ∈ C, ∃ P Q : Set G.B, Pair G P Q ∧
      AtLeast P t ∧ AtLeast Q t ∧ ¬ Available φ G P Q h := by
  classical
  by_cases all : ∀ h : ℕ, ∃ t : ℕ, 0 < h → ∀ G ∈ C, ∀ P Q, Pair G P Q →
      AtLeast P t → AtLeast Q t → Available φ G P Q h
  · obtain ⟨s, hs⟩ := Classical.axiomOfChoice all
    left
    refine ⟨L, inferInstance, φ, s, ?_⟩
    intro N
    obtain ⟨G, hg, P, Q, dis, p, q, link, hom⟩ := large_pairs ramsey wl big N
    have pair : Pair G P Q := ⟨dis, link, hom⟩
    exact ⟨G, hg, P, Q, dis, p, q, fun h pos X hx Y hy =>
      hs h pos G hg X Y (pair.shrink hx hy)⟩
  right
  push Not at all
  obtain ⟨h, fail⟩ := all
  exact ⟨h, (fail 0).1, fun t => (fail t).2⟩

/-- If the path formula fails for h, the order obtained from a separator
    works for every bridge with these endpoints. -/
theorem order_if_failed (menger : Literature.Menger) (σ : PlainScheme n c k)
    (work : ∀ M ∈ Matrices C, σ.Works M) (h : ℕ) :
    ∃ (T : Type) (_ : Finite T) (φ : GraphFormula T),
      ∀ G ∈ C, ∀ X Y V, G.Bridge X Y V → ¬ Available (pathFormula σ) G X Y h →
        ∃ s, StrictOn (X ∪ V ∪ Y) (GraphFormula.eval φ G s) := by
  obtain ⟨L, hL, lt, sep⟩ := separator_order h σ.lists σ.lists
  obtain ⟨T, hT, φ, extend⟩ := extend_order lt
  refine ⟨T, hT, φ, ?_⟩
  intro G hg X Y V bridge no
  have x := work (G.matrix X V) ⟨⟨G, hg, X, V, rfl⟩, bridge.actX⟩
  have y := work (G.matrix Y V) ⟨⟨G, hg, Y, V, rfl⟩, bridge.actY⟩
  obtain ⟨sX, dX, fx, gx⟩ := x.graphLists
  obtain ⟨sY, dY, fy, gy⟩ := y.graphLists
  have small := (GraphPaths.path_or_separator menger fx fy gx gy bridge.disjXY h).resolve_left no
  obtain ⟨s, hs⟩ := sep G X Y V sX sY dX dY fx fy gx gy small
  exact extend G X Y V s bridge hs

/-- The order on the induced graph now yields a vertex-minor, from which
    the matrix formula gives matchings of every desired size. -/
theorem second_formula
    (menger : Literature.Menger) (ding : Literature.Ding)
    (minor : OrderedMinor) (σ : PlainScheme n c k)
    (work : ∀ M ∈ Matrices C, σ.Works M) (h : ℕ) :
    ∃ (T : Type) (_ : Finite T) (ψ : GraphFormula T) (s : ℕ → ℕ),
      ∀ G ∈ C, ∀ P Q, Pair G P Q → ¬ Available (pathFormula σ) G P Q h →
      ∀ m, ∀ X ⊆ P, ∀ Y ⊆ Q, AtLeast X (s m) → AtLeast Y (s m) →
        Available ψ G X Y m := by
  obtain ⟨L, hL, lt, order⟩ := order_if_failed menger σ work h
  obtain ⟨U, hU, entry, realize⟩ := minor lt
  obtain ⟨T, hT, ψ, matchings⟩ := matrix_matching ding entry
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice matchings
  refine ⟨T, hT, ψ, s, ?_⟩
  intro G hg P Q pair no m X xp Y yq xsize ysize
  obtain ⟨X', xx, nx, sx⟩ := xsize.exact
  obtain ⟨Y', yy, ny, _⟩ := ysize.exact
  have left := Set.Subset.trans xx xp
  have right := Set.Subset.trans yy yq
  have dis := pair.1.mono left right
  obtain ⟨V, bridge⟩ := Graph.bridge pair.2.1 pair.2.2
    (Set.Subset.trans left Set.subset_union_left) (Set.Subset.trans right Set.subset_union_right)
    dis (nx.trans ny.symm)
  obtain ⟨u, ord⟩ := order G hg X' Y' V bridge (fun ok => no (ok.subset left right))
  obtain ⟨E, isMinor, distinct⟩ := bridge.minor
  obtain ⟨w, eval⟩ := realize G _ _ E u ord isMinor
  refine Available.subset (hs m G w X' Y' dis sx ?_) xx yy
  intro x hx x' hx' ne
  obtain ⟨y, hy, diff⟩ := distinct x hx x' hx' ne
  exact ⟨y, hy, fun eq => diff (((eval x (.inl hx) y (.inr hy)).symm.trans eq).trans
    (eval x' (.inl hx') y (.inr hy)))⟩

/-- Lemma 19. Once we have descriptions, one of the two formulas works
    on arbitrarily large pairs for all target sizes at once. -/
theorem matching_step
    (ramsey : Literature.Ramsey) (wl : Literature.WellLinkedCriterion)
    (menger : Literature.Menger) (ding : Literature.Ding)
    (minor : OrderedMinor) (big : UnboundedCliqueWidth C)
    (desc : PlainDescriptions (Matrices C)) : HasMatches C := by
  obtain ⟨n, c, k, σ, work⟩ := desc
  rcases first_try ramsey wl big (pathFormula σ) with done | ⟨h, _, fail⟩
  · exact done
  obtain ⟨T, hT, ψ, s, use⟩ := second_formula menger ding minor σ work h
  refine ⟨T, hT, ψ, s, ?_⟩
  intro N
  obtain ⟨G, hg, P, Q, pair, p, q, no⟩ := fail N
  exact ⟨G, hg, P, Q, pair.1, p, q, fun m _ => use G hg P Q pair no m⟩

end FiniteMain

/-- The finite theorem, assuming the activation theorem and the ordered
    vertex-minor construction. The monadically independent case uses
    just the pullback of a first-order transduction on the matrices. -/
theorem finite_from_activation
    (ramsey : Literature.Ramsey) (es : Literature.ErdosSzekeres)
    (wl : Literature.WellLinkedCriterion) (menger : Literature.Menger)
    (ding : Literature.Ding) (act : Theorem13) (minor : OrderedMinor) : Theorem1 := by
  intro C big
  have fromGraphs : FromGraphs C (FiniteMain.Matrices C) := fun _ h => h.1
  by_cases dep : MonadicallyDependent (FiniteMain.Matrices C)
  · have desc := theorem13_iff_plain.mp act _ dep (fun _ h => h.2)
    exact (FiniteMain.matching_step ramsey wl menger ding minor big desc).universal ramsey es
  exact fromGraphs.universal dep

end Seese
