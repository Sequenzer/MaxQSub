import MaxQSub.General.Cited.Catalan
import MaxQSub.General.Cited.TannakaKrein
import MaxQSub.General.Cited.PrincipalGraph.Graph
import MaxQSub.General.Cited.HaarState.Trace

namespace MaxQSub.General

open scoped ComplexOrder

variable {N : ℕ} {A : Type} [CStarAlgebra A]

namespace MagicUnitary

variable (M : MagicUnitary N A)

theorem bigelowPenneys_2014_stability (hN : 5 ≤ N) (hΔ : M.HasCoproduct) (hS : M.ContainsSym) :
    Infinite M.principalGraph.V → ∀ d, ¬ M.principalGraph.IsPath (d + 1) →
      ¬ (M.principalGraph.IsStable d ∧ M.principalGraph.IsStable (d + 1)) := by
  sorry

end MagicUnitary

end MaxQSub.General
