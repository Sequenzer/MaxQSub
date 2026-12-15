import MaxQSub.Magic
import MaxQSub.General.Maximal
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

namespace MaxQSub

open scoped TensorProduct

abbrev Poly := FreeAlgebra ℂ (Fin 6 × Fin 6)

noncomputable def coproduct : Poly →ₐ[ℂ] Poly ⊗[ℂ] Poly :=
  FreeAlgebra.lift ℂ fun x => ∑ k, FreeAlgebra.ι ℂ (x.1, k) ⊗ₜ FreeAlgebra.ι ℂ (k, x.2)

namespace MagicUnitary

variable {B : Type*} [CStarAlgebra B] (M : MagicUnitary B)

noncomputable def eval : Poly →ₐ[ℂ] B := FreeAlgebra.lift ℂ fun x => M.u x.1 x.2

def HasCoproduct : Prop :=
  ∀ f, M.eval f = 0 → Algebra.TensorProduct.map M.eval M.eval (coproduct f) = 0

def ContainsSym : Prop := ∀ f, M.eval f = 0 → ∀ σ, (perm σ).eval f = 0

def IsClassical : Prop := ∀ i j k l, Commute (M.u i j) (M.u k l)

def IsFull : Prop :=
  ∀ f, M.eval f = 0 → ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), N.eval f = 0

end MagicUnitary

theorem maximal (B : Type) [CStarAlgebra B] (M : MagicUnitary B) (hΔ : M.HasCoproduct)
    (hS : M.ContainsSym) : M.IsClassical ∨ M.IsFull :=
  (General.maximal (N := 6) le_rfl ⟨M.u, M.proj, M.row, M.col⟩ hΔ hS).imp id
    fun h f hf B' _ M' => h f hf B' ⟨M'.u, M'.proj, M'.row, M'.col⟩

end MaxQSub
