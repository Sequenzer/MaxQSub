import MaxQSub.General.Statement
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

namespace MaxQSub.General

open scoped TensorProduct

variable {N : ℕ}

abbrev Sym (N : ℕ) := Equiv.Perm (Fin N)

noncomputable def classical (N : ℕ) : MagicUnitary N (Sym N → ℂ) where
  u i j σ := (perm σ).u i j
  proj i j := ⟨funext fun σ => (perm σ).idem i j, funext fun σ => (perm σ).star_u i j⟩
  row i := funext fun σ => by simpa [Finset.sum_apply] using (perm σ).row i
  col j := funext fun σ => by simpa [Finset.sum_apply] using (perm σ).col j

theorem eval_classical_apply (f : Poly N) (σ : Sym N) : (classical N).eval f σ = (perm σ).eval f := by
  have : (Pi.evalAlgHom ℂ (fun _ : Sym N => ℂ) σ).comp (classical N).eval = (perm σ).eval := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [MagicUnitary.eval, classical]
  exact DFunLike.congr_fun this f

theorem classical_containsSym : (classical N).ContainsSym := fun f hf σ => by
  rw [← eval_classical_apply, hf, Pi.zero_apply]

theorem classical_isClassical : (classical N).IsClassical := fun _ _ _ _ => Commute.all _ _

noncomputable def pairing : (Sym N → ℂ) ⊗[ℂ] (Sym N → ℂ) →ₐ[ℂ] (Sym N × Sym N → ℂ) :=
  Algebra.TensorProduct.productMap (AlgHom.pi fun x => Pi.evalAlgHom ℂ _ x.1)
    (AlgHom.pi fun x => Pi.evalAlgHom ℂ _ x.2)

theorem pairing_tmul (a b : Sym N → ℂ) (x : Sym N × Sym N) : pairing (a ⊗ₜ b) x = a x.1 * b x.2 := rfl

theorem pairing_injective : Function.Injective (pairing (N := N)) := by
  let b := (Pi.basisFun ℂ (Sym N)).tensorProduct (Pi.basisFun ℂ (Sym N))
  have h : ∀ y, pairing y = b.equivFun y := by
    refine fun y => LinearMap.congr_fun (b.ext fun i => ?_ :
      pairing.toLinearMap = b.equivFun.toLinearMap) y
    obtain ⟨σ, τ⟩ := i
    funext x
    rw [LinearEquiv.coe_coe, Module.Basis.equivFun_self, AlgHom.toLinearMap_apply]
    simp only [b, Module.Basis.tensorProduct_apply, Pi.basisFun_apply, pairing_tmul]
    simp only [Pi.single_apply, Prod.ext_iff, eq_comm, mul_ite, mul_one, mul_zero]
    split_ifs <;> simp_all
  exact fun y z e => b.equivFun.injective (by rw [← h, ← h, e])

theorem pairing_coproduct (f : Poly N) (σ τ : Sym N) :
    pairing (Algebra.TensorProduct.map (classical N).eval (classical N).eval (coproduct f)) (σ, τ) =
      (perm (σ * τ)).eval f := by
  have : ((Pi.evalAlgHom ℂ (fun _ : Sym N × Sym N => ℂ) (σ, τ)).comp pairing).comp
      ((Algebra.TensorProduct.map (classical N).eval (classical N).eval).comp coproduct) =
      (perm (σ * τ)).eval := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [coproduct, MagicUnitary.eval, classical, perm, pairing_tmul, eq_comm]
  exact DFunLike.congr_fun this f

theorem classical_hasCoproduct : (classical N).HasCoproduct := fun f hf => pairing_injective <| by
  rw [map_zero]
  funext ⟨σ, τ⟩
  rw [pairing_coproduct, ← eval_classical_apply, hf]
  rfl

end MaxQSub.General
