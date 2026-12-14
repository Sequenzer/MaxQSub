import MaxQSub.Magic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.RingTheory.TensorProduct.Basic

namespace MaxQSub.General

open scoped TensorProduct

variable {N : ℕ}

structure MagicUnitary (N : ℕ) (A : Type*) [CStarAlgebra A] where
  u : Fin N → Fin N → A
  proj : ∀ i j, IsStarProjection (u i j)
  row : ∀ i, ∑ j, u i j = 1
  col : ∀ j, ∑ i, u i j = 1

def perm (σ : Equiv.Perm (Fin N)) : MagicUnitary N ℂ where
  u i j := if σ j = i then 1 else 0
  proj i j := by split_ifs <;> constructor <;> simp [IsIdempotentElem, IsSelfAdjoint]
  row i := by simp [← Equiv.eq_symm_apply]
  col j := by simp

abbrev Poly (N : ℕ) := FreeAlgebra ℂ (Fin N × Fin N)

noncomputable def coproduct : Poly N →ₐ[ℂ] Poly N ⊗[ℂ] Poly N :=
  FreeAlgebra.lift ℂ fun x => ∑ k, FreeAlgebra.ι ℂ (x.1, k) ⊗ₜ FreeAlgebra.ι ℂ (k, x.2)

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (M : MagicUnitary N A)

theorem idem (i j : Fin N) : M.u i j * M.u i j = M.u i j := (M.proj i j).isIdempotentElem.eq

theorem star_u (i j : Fin N) : star (M.u i j) = M.u i j := (M.proj i j).isSelfAdjoint.star_eq

theorem row_orth (i : Fin N) {j k : Fin N} (h : j ≠ k) : M.u i j * M.u i k = 0 :=
  mul_eq_zero_of_sum_eq_one (fun j => M.proj i j) (M.row i) h

theorem col_orth (j : Fin N) {i k : Fin N} (h : i ≠ k) : M.u i j * M.u k j = 0 :=
  mul_eq_zero_of_sum_eq_one (fun i => M.proj i j) (M.col j) h

noncomputable def eval : Poly N →ₐ[ℂ] A := FreeAlgebra.lift ℂ fun x => M.u x.1 x.2

def HasCoproduct : Prop :=
  ∀ f, M.eval f = 0 → Algebra.TensorProduct.map M.eval M.eval (coproduct f) = 0

def ContainsSym : Prop := ∀ f, M.eval f = 0 → ∀ σ, (perm σ).eval f = 0

def IsClassical : Prop := ∀ i j k l, Commute (M.u i j) (M.u k l)

def IsFull : Prop :=
  ∀ f, M.eval f = 0 → ∀ (A' : Type) [CStarAlgebra A'] (M' : MagicUnitary N A'), M'.eval f = 0

end MagicUnitary

end MaxQSub.General
