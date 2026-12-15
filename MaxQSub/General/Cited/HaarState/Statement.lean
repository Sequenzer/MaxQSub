import MaxQSub.General.Fixed

namespace MaxQSub.General

open scoped ComplexOrder

variable {N : ℕ} {A : Type} [CStarAlgebra A]

namespace MagicUnitary

variable (M : MagicUnitary N A)

structure HaarState where
  h : A →ₗ[ℂ] ℂ
  one : h 1 = 1
  nonneg : ∀ f, 0 ≤ h (star (M.eval f) * M.eval f)
  invariant : ∀ k J, M.IsFixed k fun I => h (M.coeff I J)

variable {M} in
def HaarState.IsFaithful (φ : M.HaarState) : Prop :=
  ∀ f, φ.h (star (M.eval f) * M.eval f) = 0 → M.eval f = 0

end MagicUnitary

end MaxQSub.General
