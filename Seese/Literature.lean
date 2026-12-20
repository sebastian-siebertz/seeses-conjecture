module

public import Seese.Patterns

/-! External inputs for the finite matrix argument. Each axiom states one
    cited result. The proofs in the other modules can use explicit hypotheses. -/

public section

namespace Seese.Literature

/-- Dreier, Mählmann and Toruńczyk, First-Order Model Checking on Monadically
    Dependent Graph Classes, arXiv:2611.08143v1, Definition 5.10 and Lemma 5.11.
    Appendix A, Lemmas A.2 and A.3, gives the version for relational structures.
    Here we specialize to the matrix language. Used in the proof of Lemma 21. -/
axiom dmt26 {C : Set RowMatrix} (hC : MonadicallyDependent C) : SquareExclusion C

end Seese.Literature
