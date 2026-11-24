import MaxQSub.Main
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

namespace MaxQSub

open scoped TensorProduct

abbrev S6 := Equiv.Perm (Fin 6)

noncomputable def classical : MagicUnitary (S6 → ℂ) where
  u i j σ := (perm σ).u i j
  proj i j := ⟨funext fun σ => (perm σ).idem i j, funext fun σ => (perm σ).star_u i j⟩
  row i := funext fun σ => by simpa [Finset.sum_apply] using (perm σ).row i
  col j := funext fun σ => by simpa [Finset.sum_apply] using (perm σ).col j

theorem eval_classical_apply (f : Poly) (σ : S6) : classical.eval f σ = (perm σ).eval f := by
  have : (Pi.evalAlgHom ℂ (fun _ : S6 => ℂ) σ).comp classical.eval = (perm σ).eval := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [MagicUnitary.eval, classical]
  exact DFunLike.congr_fun this f

theorem classical_containsSym : classical.ContainsSym := fun f hf σ => by
  rw [← eval_classical_apply, hf, Pi.zero_apply]

theorem classical_isClassical : classical.IsClassical := fun _ _ _ _ => Commute.all _ _

noncomputable def pairing : (S6 → ℂ) ⊗[ℂ] (S6 → ℂ) →ₐ[ℂ] (S6 × S6 → ℂ) :=
  Algebra.TensorProduct.productMap (AlgHom.pi fun x => Pi.evalAlgHom ℂ _ x.1)
    (AlgHom.pi fun x => Pi.evalAlgHom ℂ _ x.2)

theorem pairing_tmul (a b : S6 → ℂ) (x : S6 × S6) : pairing (a ⊗ₜ b) x = a x.1 * b x.2 := rfl

theorem pairing_injective : Function.Injective pairing := by
  let b := (Pi.basisFun ℂ S6).tensorProduct (Pi.basisFun ℂ S6)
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

theorem pairing_coproduct (f : Poly) (σ τ : S6) :
    pairing (Algebra.TensorProduct.map classical.eval classical.eval (coproduct f)) (σ, τ) =
      (perm (σ * τ)).eval f := by
  have : ((Pi.evalAlgHom ℂ (fun _ : S6 × S6 => ℂ) (σ, τ)).comp pairing).comp
      ((Algebra.TensorProduct.map classical.eval classical.eval).comp coproduct) =
      (perm (σ * τ)).eval := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [coproduct, MagicUnitary.eval, classical, perm, pairing_tmul, eq_comm]
  exact DFunLike.congr_fun this f

theorem classical_hasCoproduct : classical.HasCoproduct := fun f hf => pairing_injective <| by
  rw [map_zero]
  funext ⟨σ, τ⟩
  rw [pairing_coproduct, ← eval_classical_apply, hf]
  rfl

end MaxQSub
