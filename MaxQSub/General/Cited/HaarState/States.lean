import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Algebra.Basic

namespace MaxQSub.General

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

theorem map_star_mul_comm {ψ : A →ₗ[ℂ] ℂ} (hψ : ∀ a, 0 ≤ ψ (star a * a)) (a b : A) :
    ψ (star b * a) = star (ψ (star a * b)) := by
  have real : ∀ p : A, (ψ (star p * p)).im = 0 := fun p => (Complex.le_def.1 (hψ p)).2.symm
  have h₁ := real (a + b)
  have h₂ := real (a + Complex.I • b)
  simp only [star_add, add_mul, mul_add, star_smul, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, Complex.add_im, real a, real b, Complex.star_def, Complex.conj_I,
    Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h₁ h₂
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

theorem exists_state_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ ψ : A →ₗ[ℂ] ℂ, ψ 1 = 1 ∧ (∀ x, 0 ≤ ψ (star x * x)) ∧ ψ (star a * a) ≠ 0 := by
  have hb : IsSelfAdjoint (star a * a) := IsSelfAdjoint.star_mul_self a
  have hb0 : star a * a ≠ 0 := fun h => ha (star_mul_self_eq_zero.1 h)
  have : Nontrivial A := ⟨⟨a, 0, ha⟩⟩
  have : IsStarNormal (star a * a) := hb.isStarNormal
  obtain ⟨z, hz, hnorm⟩ :=
    exists_eNorm_spectrum_eq_spectralRadius_of_nonempty (𝕜 := ℂ) (spectrum.nonempty (star a * a))
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [hb.spectralRadius_eq_nnNorm, eNorm_zero, eq_comm, ENNReal.coe_eq_zero, nnNorm_eq_zero]
      at hnorm
    exact hb0 hnorm
  let E := StarAlgebra.elemental ℂ (star a * a)
  let b : E := ⟨star a * a, StarAlgebra.elemental.self_mem ℂ _⟩
  have hzE : z ∈ spectrum ℂ b := by
    rw [StarSubalgebra.spectrum_eq (hS := StarAlgebra.elemental.isClosed ℂ _)]
    exact hz
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 hzE
  let p : Submodule ℂ A := Subalgebra.toSubmodule E.toSubalgebra
  let ι : p →L[ℂ] E :=
    { toFun x := ⟨x.1, x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := continuous_induced_rng.2 continuous_subtypeVal }
  let f : StrongDual ℂ p := (WeakDual.toStrongDual (χ : WeakDual ℂ E)).comp ι
  obtain ⟨g, hg, hgnorm⟩ := exists_extension_norm_eq p f
  have hg1 : g 1 = 1 := by
    rw [hg ⟨1, E.one_mem⟩]
    exact map_one χ
  have hgb : g (star a * a) = z := by
    rw [hg ⟨star a * a, StarAlgebra.elemental.self_mem ℂ _⟩]
    exact hχ
  have hle : ‖f‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul (WeakDual.CharacterSpace.norm_toStrongDual_le_one χ) le_rfl (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    rfl
  have hnorm1 : ‖g‖ = 1 := by
    refine le_antisymm (hgnorm ▸ hle) ?_
    have := g.le_opNorm 1
    rwa [hg1, norm_one, norm_one, mul_one] at this
  refine ⟨g.toLinearMap, hg1, fun x => ?_, by simpa [hgb] using hz0⟩
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hmono : Monotone g :=
    ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.2 (by rw [hnorm1, hg1]; simp)
  simpa using hmono (star_mul_self_nonneg x)

end MaxQSub.General
