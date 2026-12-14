import MaxQSub.General.Fixed
import Mathlib.Algebra.BigOperators.Finprod

namespace MaxQSub.General

open scoped ComplexOrder

variable {N : ℕ} {A : Type} [CStarAlgebra A]

structure RootedGraph where
  V : Type
  root : V
  edges : V → V → ℕ
  depth : V → ℕ
  edges_symm : ∀ v w, edges v w = edges w v
  locallyFinite : ∀ v, {w | edges v w ≠ 0}.Finite
  depth_eq_zero : ∀ v, depth v = 0 ↔ v = root
  depth_step : ∀ v w, edges v w ≠ 0 → depth w = depth v + 1 ∨ depth v = depth w + 1
  exists_parent : ∀ v, v ≠ root → ∃ w, edges w v ≠ 0 ∧ depth v = depth w + 1

namespace RootedGraph

variable (Γ : RootedGraph)

noncomputable def walks : ℕ → Γ.V → Γ.V → ℕ
  | 0, v, w => open scoped Classical in if v = w then 1 else 0
  | r + 1, v, w => ∑ᶠ t, Γ.edges v t * walks r t w

def IsPath (n : ℕ) : Prop :=
  (∀ j ≤ n, ∃! v, Γ.depth v = j) ∧
    ∀ v w, Γ.depth w = Γ.depth v + 1 → Γ.depth w ≤ n → Γ.edges v w = 1

def IsStable (d : ℕ) : Prop :=
  ∀ v w, Γ.depth v = d → Γ.depth w = d + 1 → Γ.edges v w ≠ 0 → Γ.edges v w = 1 ∧
    (∀ w', Γ.depth w' = d + 1 → Γ.edges v w' ≠ 0 → w' = w) ∧
    ∀ v', Γ.depth v' = d → Γ.edges v' w ≠ 0 → v' = v

end RootedGraph

namespace MagicUnitary

variable (M : MagicUnitary N A)

structure HaarState where
  h : A →ₗ[ℂ] ℂ
  one : h 1 = 1
  nonneg : ∀ f, 0 ≤ h (star (M.eval f) * M.eval f)
  faithful : ∀ f, h (star (M.eval f) * M.eval f) = 0 → M.eval f = 0
  invariant : ∀ k J, M.IsFixed k fun I => h (M.coeff I J)

theorem woronowicz_1987_theorem_4_2_haarState (hΔ : M.HasCoproduct) (hS : M.ContainsSym) :
    Nonempty M.HaarState := by
  sorry

theorem woronowicz_1988_banicaCollins_2007_tannakaKrein (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (hfree : ∀ k z, M.IsFixed k z → ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I []) :
    M.IsFull := by
  sorry

theorem jones_2021_bigelowPenneys_2014_principalGraph (hN : 5 ≤ N) (hΔ : M.HasCoproduct)
    (hS : M.ContainsSym) : ∃ Γ : RootedGraph,
      (∀ r, Module.finrank ℂ (M.fixedSpace r) = Γ.walks (2 * r) Γ.root Γ.root) ∧
      (Infinite Γ.V → ∀ d, ¬ Γ.IsPath (d + 1) → ¬ (Γ.IsStable d ∧ Γ.IsStable (d + 1))) := by
  sorry

end MagicUnitary

end MaxQSub.General
