import MaxQSub.General.Cited.HaarState.Existence
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace MaxQSub.General

open scoped InnerProductSpace ComplexOrder
open UniformSpace

variable {N : ℕ} {A : Type} [CStarAlgebra A]

namespace MagicUnitary

variable {M : MagicUnitary N A}

theorem sum_coeff_self (r : ℕ) : ∑ I ∈ words N r, M.coeff I I = M.character ^ r := by
  induction r with
  | zero => simp [sum_words_zero, coeff]
  | succ r ih => simp [sum_words_succ, coeff, ← Finset.mul_sum, ih, character, ← Finset.sum_mul,
      pow_succ']

namespace HaarState

variable (φ : M.HaarState) (r : ℕ)

noncomputable def haarMatrix : (words N r → ℂ) →ₗ[ℂ] (words N r → ℂ) where
  toFun v I := ∑ J : words N r, φ.h (M.coeff I J) * v J
  map_add' v w := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem haarMatrix_apply (v : words N r → ℂ) (I : words N r) :
    φ.haarMatrix r v I = ∑ J : words N r, φ.h (M.coeff I J) * v J := rfl

theorem haarMatrix_fixed {z : Word N → ℂ} (hz : M.IsFixed r z) (I : words N r) :
    φ.haarMatrix r (fun J => z J) I = z I := by
  have := congrArg φ.h (hz I (mem_words.1 I.2))
  simp only [map_sum, map_smul, smul_eq_mul, φ.one, mul_one] at this
  rw [haarMatrix_apply, ← this, ← Finset.sum_coe_sort (words N r)]
  simp [mul_comm]

theorem isFixed_column (v : words N r → ℂ) :
    M.IsFixed r fun I => ∑ J : words N r, φ.h (M.coeff I J) * v J := by
  intro I hI
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have := φ.invariant r J I hI
  simp only [mul_comm _ (v J), ← smul_smul, ← Finset.smul_sum, this]

noncomputable def extend (v : words N r → ℂ) : Word N → ℂ :=
  fun I => if h : I ∈ words N r then v ⟨I, h⟩ else 0

theorem extend_mem_fixedSpace (v : words N r → ℂ) :
    extend r (φ.haarMatrix r v) ∈ M.fixedSpace r := by
  refine ⟨(φ.isFixed_column r v).congr fun I hI => ?_, fun I hI => ?_⟩
  · simp [extend, mem_words.2 hI, haarMatrix_apply]
  · simp [extend, mem_words, hI]

theorem haarMatrix_idem (v : words N r → ℂ) :
    φ.haarMatrix r (φ.haarMatrix r v) = φ.haarMatrix r v := by
  ext I
  have h := (φ.extend_mem_fixedSpace r v).1
  convert φ.haarMatrix_fixed r h I using 2
  · ext J; simp [extend]
  · simp [extend]

noncomputable def restrict : M.fixedSpace r →ₗ[ℂ] LinearMap.range (φ.haarMatrix r) where
  toFun z := ⟨fun I => z.1 I, ⟨fun I => z.1 I, funext (φ.haarMatrix_fixed r z.2.1)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_bijective : Function.Bijective (φ.restrict r) := by
  refine ⟨fun z w h => Subtype.ext (funext fun I => ?_), fun ⟨v, w, hw⟩ => ?_⟩
  · by_cases hI : I.length = r
    · exact congrFun (congrArg Subtype.val h) ⟨I, mem_words.2 hI⟩
    · rw [z.2.2 I hI, w.2.2 I hI]
  · refine ⟨⟨_, φ.extend_mem_fixedSpace r w⟩, Subtype.ext (funext fun I => ?_)⟩
    simp [restrict, extend, ← hw]

theorem moment_eq : φ.h (M.character ^ r) = Module.finrank ℂ (M.fixedSpace r) := by
  have hproj : LinearMap.IsProj (LinearMap.range (φ.haarMatrix r)) (φ.haarMatrix r) :=
    ⟨fun v => LinearMap.mem_range_self _ v, fun _ ⟨w, hw⟩ => hw ▸ φ.haarMatrix_idem r w⟩
  rw [(LinearEquiv.ofBijective _ (φ.restrict_bijective r)).finrank_eq, ← hproj.trace,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (words N r)), Matrix.trace,
    ← sum_coeff_self, map_sum, ← Finset.sum_coe_sort (words N r)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp [haarMatrix_apply, Pi.single_apply]

theorem star_map_star_mul (f g : Poly N) :
    star (φ.h (star (M.eval f) * M.eval g)) = φ.h (star (M.eval g) * M.eval f) := by
  have real : ∀ p : Poly N, (φ.h (star (M.eval p) * M.eval p)).im = 0 := fun p =>
    (Complex.le_def.1 (φ.nonneg p)).2.symm
  have h₁ := real (f + g)
  have h₂ := real (f + Complex.I • g)
  simp only [map_add, map_smul, star_add, add_mul, mul_add, star_smul, smul_mul_assoc,
    mul_smul_comm, smul_eq_mul, Complex.add_im, real f, real g, Complex.star_def, Complex.conj_I,
    Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im] at h₁ h₂
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

@[nolint unusedArguments]
def PreL2 (_φ : M.HaarState) : Type := Poly N

instance : AddCommGroup φ.PreL2 := inferInstanceAs (AddCommGroup (Poly N))

instance : Module ℂ φ.PreL2 := inferInstanceAs (Module ℂ (Poly N))

def toPreL2 : Poly N ≃ₗ[ℂ] φ.PreL2 := LinearEquiv.refl ℂ _

noncomputable abbrev preL2Core : PreInnerProductSpace.Core ℂ φ.PreL2 where
  inner f g := φ.h (star (M.eval (φ.toPreL2.symm f)) * M.eval (φ.toPreL2.symm g))
  conj_inner_symm f g := φ.star_map_star_mul _ _
  re_inner_nonneg f := (Complex.le_def.1 (φ.nonneg _)).1
  add_left f g k := by simp [add_mul]
  smul_left f g c := by simp

noncomputable instance : SeminormedAddCommGroup φ.PreL2 :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := φ.preL2Core)

noncomputable instance : InnerProductSpace ℂ φ.PreL2 := InnerProductSpace.ofCore φ.preL2Core

abbrev L2 := Completion φ.PreL2

noncomputable def embed : φ.PreL2 →L[ℂ] φ.L2 := Completion.toComplL

noncomputable def vec : Poly N →ₗ[ℂ] φ.L2 := φ.embed.toLinearMap ∘ₗ φ.toPreL2.toLinearMap

theorem vec_apply (f : Poly N) : φ.vec f = ((φ.toPreL2 f : φ.PreL2) : φ.L2) := rfl

theorem inner_vec (f g : Poly N) :
    ⟪φ.vec f, φ.vec g⟫_ℂ = φ.h (star (M.eval f) * M.eval g) := by
  rw [vec_apply, vec_apply, Completion.inner_coe]
  rfl

theorem norm_toPreL2_sq (f : Poly N) :
    ‖φ.toPreL2 f‖ ^ 2 = (φ.h (star (M.eval f) * M.eval f)).re := by
  rw [@norm_sq_eq_re_inner ℂ]
  rfl

theorem norm_vec_sq (f : Poly N) : ‖φ.vec f‖ ^ 2 = (φ.h (star (M.eval f) * M.eval f)).re := by
  rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vec]

theorem denseRange_embed : DenseRange φ.embed := Completion.denseRange_coe

theorem isUniformInducing_embed : IsUniformInducing φ.embed :=
  Completion.isUniformInducing_coe _

theorem vec_eq_zero {f : Poly N} (hf : M.eval f = 0) : φ.vec f = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_vec_sq, hf]
  simp

theorem vec_congr {f g : Poly N} (h : M.eval f = M.eval g) : φ.vec f = φ.vec g := by
  rw [← sub_eq_zero, ← map_sub]
  exact φ.vec_eq_zero (by rw [map_sub, h, sub_self])

theorem re_le_of_unit (i j : Fin N) (f : Poly N) :
    (φ.h (star (M.eval (FreeAlgebra.ι ℂ (i, j) * f)) * M.eval (FreeAlgebra.ι ℂ (i, j) * f))).re ≤
      (φ.h (star (M.eval f) * M.eval f)).re := by
  have h := (Complex.le_def.1 (φ.nonneg ((1 - FreeAlgebra.ι ℂ (i, j)) * f))).1
  have hu : M.eval (FreeAlgebra.ι ℂ (i, j)) = M.u i j := by simp [eval]
  have key : star (M.eval ((1 - FreeAlgebra.ι ℂ (i, j)) * f)) * M.eval ((1 - FreeAlgebra.ι ℂ (i, j)) * f) =
      star (M.eval f) * M.eval f - star (M.eval (FreeAlgebra.ι ℂ (i, j) * f)) *
        M.eval (FreeAlgebra.ι ℂ (i, j) * f) := by
    simp only [map_mul, map_sub, map_one, hu, star_mul, star_sub, star_one, M.star_u]
    simp only [mul_assoc, sub_mul, mul_sub, one_mul, mul_one, ← mul_assoc (M.u i j), M.idem]
    abel
  rw [key, map_sub, Complex.sub_re] at h
  simpa using h

noncomputable def mulOp (g : Poly N) : φ.PreL2 →ₗ[ℂ] φ.PreL2 :=
  φ.toPreL2.toLinearMap ∘ₗ LinearMap.mulLeft ℂ g ∘ₗ φ.toPreL2.symm.toLinearMap

theorem norm_mulOp_le (i j : Fin N) (f : φ.PreL2) :
    ‖φ.mulOp (FreeAlgebra.ι ℂ (i, j)) f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact ((φ.norm_toPreL2_sq _).trans_le (φ.re_le_of_unit i j _)).trans (φ.norm_toPreL2_sq _).ge

noncomputable def unitOp (i j : Fin N) : φ.L2 →L[ℂ] φ.L2 :=
  (φ.embed.comp ((φ.mulOp (FreeAlgebra.ι ℂ (i, j))).mkContinuous 1 (φ.norm_mulOp_le i j))).extend
    φ.embed

theorem unitOp_vec (i j : Fin N) (f : Poly N) :
    φ.unitOp i j (φ.vec f) = φ.vec (FreeAlgebra.ι ℂ (i, j) * f) :=
  ContinuousLinearMap.extend_eq _ φ.denseRange_embed φ.isUniformInducing_embed _

noncomputable def op : Poly N →ₐ[ℂ] (φ.L2 →L[ℂ] φ.L2) := FreeAlgebra.lift ℂ fun x => φ.unitOp x.1 x.2

theorem op_vec (g f : Poly N) : φ.op g (φ.vec f) = φ.vec (g * f) := by
  induction g using FreeAlgebra.induction generalizing f with
  | grade0 c => simp [op, Algebra.algebraMap_eq_smul_one]
  | grade1 x => simp [op, unitOp_vec]
  | mul g g' hg hg' => simp [hg, hg', mul_assoc]
  | add g g' hg hg' => simp [hg, hg', add_mul]

theorem ext_vec {S T : φ.L2 →L[ℂ] φ.L2} (h : ∀ f, S (φ.vec f) = T (φ.vec f)) : S = T := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq S.continuous T.continuous
  | ih a => exact h (φ.toPreL2.symm a)

theorem op_congr {g g' : Poly N} (h : M.eval g = M.eval g') : φ.op g = φ.op g' :=
  φ.ext_vec fun f => by
    rw [op_vec, op_vec]
    exact φ.vec_congr (by rw [map_mul, map_mul, h])

theorem inner_op {g g' : Poly N} (h : star (M.eval g) = M.eval g') (x y : φ.L2) :
    ⟪φ.op g x, y⟫_ℂ = ⟪x, φ.op g' y⟫_ℂ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a b =>
    change ⟪φ.op g (φ.vec (φ.toPreL2.symm a)), φ.vec (φ.toPreL2.symm b)⟫_ℂ =
      ⟪φ.vec (φ.toPreL2.symm a), φ.op g' (φ.vec (φ.toPreL2.symm b))⟫_ℂ
    rw [op_vec, op_vec, inner_vec, inner_vec]
    simp only [_root_.map_mul (M.eval), star_mul, h, mul_assoc]

theorem isStarProjection_unit (i j : Fin N) : IsStarProjection (φ.op (FreeAlgebra.ι ℂ (i, j))) := by
  have hu : M.eval (FreeAlgebra.ι ℂ (i, j)) = M.u i j := by simp [eval]
  refine ⟨?_, (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 fun x y =>
    φ.inner_op (by rw [hu, M.star_u]) x y⟩
  rw [IsIdempotentElem, ← map_mul]
  exact φ.op_congr (by rw [map_mul, hu, M.idem])

noncomputable def charOp : φ.L2 →L[ℂ] φ.L2 := φ.op (∑ a, FreeAlgebra.ι ℂ (a, a))

theorem charOp_eq : φ.charOp = ∑ a, φ.op (FreeAlgebra.ι ℂ (a, a)) := map_sum _ _ _

theorem isSelfAdjoint_charOp : IsSelfAdjoint φ.charOp := by
  rw [charOp_eq]
  exact isSelfAdjoint_sum _ fun a _ => (φ.isStarProjection_unit a a).isSelfAdjoint

theorem charOp_nonneg : 0 ≤ φ.charOp := by
  rw [charOp_eq]
  exact Finset.sum_nonneg fun a _ => (φ.isStarProjection_unit a a).nonneg

theorem charOp_le : φ.charOp ≤ algebraMap ℝ _ (N : ℝ) := by
  rw [charOp_eq, show algebraMap ℝ (φ.L2 →L[ℂ] φ.L2) (N : ℝ) = ∑ _a : Fin N, 1 by simp]
  exact Finset.sum_le_sum fun a _ => (φ.isStarProjection_unit a a).le_one

theorem spectrum_charOp {t : ℝ} (ht : t ∈ spectrum ℝ φ.charOp) : 0 ≤ t ∧ t ≤ N :=
  ⟨spectrum_nonneg_of_nonneg φ.charOp_nonneg ht,
    (le_algebraMap_iff_spectrum_le (a := φ.charOp) φ.isSelfAdjoint_charOp).1 φ.charOp_le t ht⟩

theorem norm_vec_one : ‖φ.vec 1‖ = 1 := by
  have h := φ.norm_vec_sq 1
  simp only [map_one, star_one, mul_one, φ.one, Complex.one_re] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using h)

theorem inner_charOp_pow (r : ℕ) :
    ⟪φ.vec 1, (φ.charOp ^ r) (φ.vec 1)⟫_ℂ = φ.h (M.character ^ r) := by
  rw [charOp, ← map_pow, op_vec, inner_vec]
  simp [eval, character]

theorem inner_self_of_isStarProjection {P : φ.L2 →L[ℂ] φ.L2} (hP : IsStarProjection P)
    (ξ : φ.L2) : ⟪ξ, P ξ⟫_ℂ = (‖P ξ‖ ^ 2 : ℝ) := by
  have hPP : P (P ξ) = P ξ := congrArg (· ξ) hP.isIdempotentElem.eq
  have hs : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint
  conv_lhs => rw [← hPP]
  rw [← hs ξ (P ξ), inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem unit_fixed {ξ : φ.L2} (hξ : φ.charOp ξ = (N : ℂ) • ξ) (a : Fin N) :
    φ.op (FreeAlgebra.ι ℂ (a, a)) ξ = ξ := by
  have hsum : ∑ b, ((‖(1 - φ.op (FreeAlgebra.ι ℂ (b, b))) ξ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    simp_rw [← φ.inner_self_of_isStarProjection (φ.isStarProjection_unit _ _).one_sub,
      ← inner_sum, ← sum_apply, Finset.sum_sub_distrib, ← charOp_eq]
    simp [hξ, Nat.cast_smul_eq_nsmul]
  have hreal : ∑ b, ‖(1 - φ.op (FreeAlgebra.ι ℂ (b, b))) ξ‖ ^ 2 = 0 := by exact_mod_cast hsum
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    sq_nonneg ‖(1 - φ.op (FreeAlgebra.ι ℂ (b, b))) ξ‖).1 hreal a (Finset.mem_univ a)
  rw [sq_eq_zero_iff, norm_eq_zero, sub_apply, sub_eq_zero] at h0
  exact h0.symm

theorem op_counit {ξ : φ.L2} (hξ : φ.charOp ξ = (N : ℂ) • ξ) (f : Poly N) :
    φ.op f ξ = (perm 1).eval f • ξ := by
  induction f using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x =>
    obtain ⟨i, j⟩ := x
    by_cases hij : j = i
    · subst hij
      have : (perm 1).eval (FreeAlgebra.ι ℂ (j, j)) = 1 := by simp [eval, perm]
      rw [this, one_smul, φ.unit_fixed hξ]
    · have : (perm 1).eval (FreeAlgebra.ι ℂ (i, j)) = 0 := by simp [eval, perm, hij]
      rw [this, zero_smul]
      conv_lhs => rw [← φ.unit_fixed hξ i]
      rw [← mul_apply_eq_comp, ← map_mul,
        φ.op_congr (g' := 0) (by simp [eval, M.row_orth i hij])]
      simp
  | mul f g hf hg => simp [hf, hg, smul_smul, mul_comm]
  | add f g hf hg => simp [hf, hg, add_smul]

theorem counit_bound {ξ : φ.L2} (hξ : φ.charOp ξ = (N : ℂ) • ξ) (h0 : ⟪φ.vec 1, ξ⟫_ℂ ≠ 0) :
    ∃ C, ∀ f, ‖(perm 1).eval f‖ ^ 2 ≤ C * (φ.h (star (M.eval f) * M.eval f)).re := by
  refine ⟨‖ξ‖ ^ 2 / ‖⟪φ.vec 1, ξ⟫_ℂ‖ ^ 2, fun f => ?_⟩
  obtain ⟨g, hg, hg'⟩ := M.exists_star f
  have key : (perm 1).eval g * ⟪φ.vec 1, ξ⟫_ℂ = ⟪φ.vec f, ξ⟫_ℂ := by
    rw [← inner_smul_right, ← φ.op_counit hξ, ← φ.inner_op hg, op_vec, mul_one]
  have hε : ‖(perm 1).eval f‖ = ‖(perm 1).eval g‖ := by rw [← hg' 1, norm_star]
  have hpos : 0 < ‖⟪φ.vec 1, ξ⟫_ℂ‖ := norm_pos_iff.2 h0
  rw [← norm_vec_sq, div_mul_eq_mul_div, le_div_iff₀ (by positivity), hε, ← mul_pow, ← norm_mul,
    key, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem exists_bumps (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ b c : ℝ → ℝ, Continuous b ∧ Continuous c ∧
    b x = 1 ∧ (∀ t, c t * b t = b t) ∧ ∀ t, ‖(t - x) * c t‖ ≤ ε := by
  refine ⟨fun t => max 0 (1 - 2 * |t - x| / ε), fun t => min 1 (max 0 (2 - 2 * |t - x| / ε)),
    by fun_prop, by fun_prop, by simp, fun t => ?_, fun t => ?_⟩
  · dsimp only
    rcases lt_or_ge (2 * |t - x| / ε) 1 with h | h
    · rw [min_eq_left (le_max_of_le_right (by linarith : (1 : ℝ) ≤ 2 - 2 * |t - x| / ε)), one_mul]
    · rw [max_eq_left (by linarith : 1 - 2 * |t - x| / ε ≤ 0), mul_zero]
  · dsimp only
    have hc0 : 0 ≤ min 1 (max 0 (2 - 2 * |t - x| / ε)) := le_min zero_le_one (le_max_left _ _)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0]
    rcases lt_or_ge |t - x| ε with h | h
    · calc _ ≤ |t - x| * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
        _ ≤ ε := by linarith
    · have : 2 - 2 * |t - x| / ε ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ hε]
        linarith
      rw [max_eq_left this, min_eq_right zero_le_one, mul_zero]
      exact hε.le

theorem sub_mul_cfc {x : ℝ} {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c)
    (hcb : ∀ t, c t * b t = b t) :
    (φ.charOp - algebraMap ℝ _ x) * cfc b φ.charOp =
      cfc (fun t => (t - x) * c t) φ.charOp * cfc b φ.charOp := by
  have hT := φ.isSelfAdjoint_charOp
  have hsub : cfc (fun t => t - x) φ.charOp = φ.charOp - algebraMap ℝ _ x := by
    rw [cfc_sub (fun t => t) (fun _ => x) φ.charOp, cfc_id' ℝ φ.charOp, cfc_const x φ.charOp]
  rw [← hsub, ← cfc_mul (fun t => t - x) b φ.charOp (by fun_prop) hb.continuousOn,
    ← cfc_mul (fun t => (t - x) * c t) b φ.charOp (by fun_prop) hb.continuousOn]
  exact cfc_congr fun t _ => by rw [mul_assoc, hcb]

theorem exists_approx_eigen {x : ℝ} (hx : x ∈ spectrum ℝ φ.charOp) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : φ.L2, ‖ζ‖ = 1 ∧ ‖φ.charOp ζ - (x : ℂ) • ζ‖ ≤ ε := by
  have hT := φ.isSelfAdjoint_charOp
  obtain ⟨b, c, hb, hc, hbx, hcb, hd⟩ := exists_bumps x hε
  have h1 : (1 : ℝ) ∈ spectrum ℝ (cfc b φ.charOp) := by
    rw [cfc_map_spectrum b φ.charOp]
    exact ⟨x, hx, hbx⟩
  obtain ⟨η, hη⟩ : ∃ η, cfc b φ.charOp η ≠ 0 := by
    by_contra h
    push Not at h
    rw [show cfc b φ.charOp = 0 from ContinuousLinearMap.ext h, spectrum.mem_iff] at h1
    simp at h1
  have hunit := norm_smul_inv_norm (𝕜 := ℂ) hη
  refine ⟨_, hunit, ?_⟩
  have hD := congrArg (fun S => S η) (φ.sub_mul_cfc (x := x) hb hc hcb)
  simp only [mul_apply_eq_comp, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
    one_apply_eq_self] at hD
  have hD' : φ.charOp (cfc b φ.charOp η) - (x : ℂ) • cfc b φ.charOp η =
      cfc (fun t => (t - x) * c t) φ.charOp (cfc b φ.charOp η) := by
    rw [← hD]
    congr 1
  rw [map_smul, smul_comm, ← smul_sub, hD', ← map_smul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hunit, mul_one]
  exact norm_cfc_le hε.le fun t _ => hd t

noncomputable def vecState (ζ : φ.L2) : Poly N →ₗ[ℂ] ℂ where
  toFun f := ⟪ζ, φ.op f ζ⟫_ℂ
  map_add' f g := by simp [inner_add_right]
  map_smul' c f := by simp [inner_smul_right]

theorem vecState_mul_star (ζ : φ.L2) {f g : Poly N} (h : star (M.eval f) = M.eval g) :
    φ.vecState ζ (g * f) = (‖φ.op f ζ‖ ^ 2 : ℝ) := by
  change ⟪ζ, φ.op (g * f) ζ⟫_ℂ = _
  rw [map_mul, mul_apply_eq_comp, ← φ.inner_op h, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem norm_vecState_le {ζ : φ.L2} (hζ : ‖ζ‖ = 1) (f : Poly N) :
    ‖φ.vecState ζ f‖ ≤ ‖φ.op f‖ := by
  change ‖⟪ζ, φ.op f ζ⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm (𝕜 := ℂ) ζ (φ.op f ζ)).trans ?_
  rw [hζ, one_mul]
  simpa [hζ] using (φ.op f).le_opNorm ζ

theorem exists_limit {ζ : ℕ → φ.L2} (hζ : ∀ n, ‖ζ n‖ = 1) (f : Poly N) :
    ∃ a, Filter.Tendsto (fun n => φ.vecState (ζ n) f) (Filter.hyperfilter ℕ) (nhds a) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) ‖φ.op f‖).ultrafilter_le_nhds
    ((Filter.hyperfilter ℕ).map fun n => φ.vecState (ζ n) f)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun n => by
      simpa using φ.norm_vecState_le (hζ n) f)))
  exact ⟨a, ha⟩

theorem nonempty_spectralState {x : ℝ} (hx : x ∈ spectrum ℝ φ.charOp) :
    Nonempty (M.SpectralState x) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  choose ζ hζ hζx using fun n : ℕ => φ.exists_approx_eigen hx (hpos n)
  let U : Filter ℕ := Filter.hyperfilter ℕ
  let ψ : Poly N → ℂ := fun f => U.limUnder fun n => φ.vecState (ζ n) f
  have hψ : ∀ f, Filter.Tendsto (fun n => φ.vecState (ζ n) f) U (nhds (ψ f)) := fun f =>
    tendsto_nhds_limUnder (φ.exists_limit hζ f)
  let Ψ : Poly N →ₗ[ℂ] ℂ :=
    { toFun := ψ
      map_add' := fun f g => tendsto_nhds_unique (by simpa using hψ (f + g)) ((hψ f).add (hψ g))
      map_smul' := fun c f => tendsto_nhds_unique (by simpa using hψ (c • f)) ((hψ f).const_mul c) }
  have hker : ∀ f, M.eval f = 0 → Ψ f = 0 := fun f hf =>
    tendsto_nhds_unique (hψ f) (by
      simp only [vecState, LinearMap.coe_mk, AddHom.coe_mk, φ.op_congr (g' := 0) (by simpa using hf),
        map_zero, zero_apply, inner_zero_right]
      exact tendsto_const_nhds)
  obtain ⟨ω, hω⟩ := M.exists_extend_eval Ψ hker
  have hsq : ∀ f, ∃ g, star (M.eval f) * M.eval f = M.eval (g * f) ∧ star (M.eval f) = M.eval g :=
    fun f => by
      obtain ⟨g, hg, -⟩ := M.exists_star f
      exact ⟨g, by rw [map_mul, hg], hg⟩
  have hlimreal : ∀ {u : ℕ → ℝ} {a : ℂ}, Filter.Tendsto (fun n => (u n : ℂ)) U (nhds a) →
      (∀ n, 0 ≤ u n) → 0 ≤ a := fun {u a} h hu => by
    have hre := (Complex.continuous_re.tendsto a).comp h
    have him := (Complex.continuous_im.tendsto a).comp h
    simp only [Function.comp_def, Complex.ofReal_re, Complex.ofReal_im] at hre him
    exact Complex.le_def.2 ⟨by simpa using ge_of_tendsto' hre hu,
      (tendsto_nhds_unique tendsto_const_nhds him).trans (by simp)⟩
  refine ⟨{ φ := ω, one := ?_, nonneg := fun f => ?_, eigen := ?_ }⟩
  · rw [← map_one M.eval, hω]
    refine tendsto_nhds_unique (hψ 1) ?_
    simp only [vecState, LinearMap.coe_mk, AddHom.coe_mk, map_one, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, hζ, one_pow]
    exact tendsto_const_nhds
  · obtain ⟨g, hfg, hg⟩ := hsq f
    rw [hfg, hω]
    show 0 ≤ ψ (g * f)
    refine hlimreal (u := fun n => ‖φ.op f (ζ n)‖ ^ 2) ?_ fun n => sq_nonneg _
    simpa only [φ.vecState_mul_star _ hg] using hψ (g * f)
  · let e : Poly N := ∑ a, FreeAlgebra.ι ℂ (a, a) - algebraMap ℂ _ (x : ℂ)
    have he : M.eval e = M.character - (x : ℂ) • 1 := by
      rw [map_sub, eval_character, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    have hop : ∀ v, φ.op e v = φ.charOp v - (x : ℂ) • v := fun v => by
      rw [map_sub, AlgHom.commutes, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self]
      rfl
    obtain ⟨g, hfg, hg⟩ := hsq e
    rw [← he, hfg, hω]
    refine tendsto_nhds_unique (hψ (g * e)) ?_
    simp only [φ.vecState_mul_star _ hg, hop]
    have hlim : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) U (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left (Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
    have := Complex.continuous_ofReal.tendsto 0 |>.comp (squeeze_zero (fun n => sq_nonneg _)
      (fun n => pow_le_pow_left₀ (norm_nonneg _) (hζx n) 2) hlim)
    simpa [Function.comp_def] using this

theorem trichotomy {x₀ : ℝ} (hx₀ : 0 < x₀) (hx₀' : x₀ < N) :
    (∃ x, x₀ ≤ x ∧ x < N ∧ Nonempty (M.SpectralState x)) ∨
      (∃ x₁, 0 ≤ x₁ ∧ x₁ < x₀ ∧ ∀ r, (φ.h (M.character ^ r)).re ≤ x₁ ^ r) ∨
      ∃ C, ∀ f, ‖(perm 1).eval f‖ ^ 2 ≤ C * (φ.h (star (M.eval f) * M.eval f)).re := by
  have hT := φ.isSelfAdjoint_charOp
  by_cases hA : ∃ x ∈ spectrum ℝ φ.charOp, x₀ ≤ x ∧ x < N
  · obtain ⟨x, hx, hx₀x, hxN⟩ := hA
    exact Or.inl ⟨x, hx₀x, hxN, φ.nonempty_spectralState hx⟩
  right
  have hhigh : ∀ t ∈ spectrum ℝ φ.charOp, x₀ ≤ t → t = N := fun t ht h =>
    le_antisymm (φ.spectrum_charOp ht).2 (not_lt.1 fun h' => hA ⟨t, ht, h, h'⟩)
  obtain ⟨x₁, hx₁0, hx₁x₀, hlow⟩ : ∃ x₁, 0 ≤ x₁ ∧ x₁ < x₀ ∧
      ∀ t ∈ spectrum ℝ φ.charOp, t < x₀ → t ≤ x₁ := by
    by_cases hK : (spectrum ℝ φ.charOp ∩ Set.Iic x₀).Nonempty
    · obtain ⟨x₁, ⟨hσ, hle⟩, hmax⟩ :=
        ((ContinuousFunctionalCalculus.isCompact_spectrum φ.charOp).inter_right
          isClosed_Iic).exists_isMaxOn hK continuousOn_id
      refine ⟨x₁, (φ.spectrum_charOp hσ).1, lt_of_le_of_ne hle fun h => ?_, fun t ht htx =>
        hmax ⟨ht, htx.le⟩⟩
      exact hx₀'.ne (h ▸ hhigh x₁ hσ h.ge)
    · exact ⟨0, le_rfl, hx₀, fun t ht htx => absurd ⟨t, ht, htx.le⟩ hK⟩
  obtain ⟨g, hgc, hg⟩ : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ spectrum ℝ φ.charOp,
      (0 ≤ t ∧ t ≤ x₁ ∧ g t = 0) ∨ (t = N ∧ g t = 1) := by
    refine ⟨fun t => min 1 (max 0 ((t - x₁) / (N - x₁))), by fun_prop, fun t ht => ?_⟩
    rcases lt_or_ge t x₀ with h | h
    · refine Or.inl ⟨(φ.spectrum_charOp ht).1, hlow t ht h, ?_⟩
      show min 1 (max 0 ((t - x₁) / (N - x₁))) = 0
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [hlow t ht h]) (by linarith))]
      simp
    · refine Or.inr ⟨hhigh t ht h, ?_⟩
      simp only [hhigh t ht h, div_self (show (N : ℝ) - x₁ ≠ 0 by linarith)]
      simp
  have hPsa : IsSelfAdjoint (cfc g φ.charOp) := cfc_predicate g φ.charOp
  have hPP : cfc g φ.charOp * cfc g φ.charOp = cfc g φ.charOp := by
    rw [← cfc_mul g g φ.charOp hgc.continuousOn hgc.continuousOn]
    refine cfc_congr fun t ht => ?_
    rcases hg t ht with ⟨-, -, h⟩ | ⟨-, h⟩ <;> simp [h]
  have hTP : φ.charOp * cfc g φ.charOp = (N : ℝ) • cfc g φ.charOp := by
    have h := cfc_mul (fun t => t) g φ.charOp continuousOn_id hgc.continuousOn
    rw [cfc_id' ℝ φ.charOp] at h
    rw [← h, ← cfc_smul (N : ℝ) g φ.charOp hgc.continuousOn]
    refine cfc_congr fun t ht => ?_
    rcases hg t ht with ⟨-, -, h⟩ | ⟨h, -⟩ <;> simp [h]
  have hrest : ∀ r : ℕ, Continuous fun t : ℝ => t ^ r * (1 - g t) := fun r =>
    (continuous_pow r).mul (continuous_const.sub hgc)
  have hpow : ∀ r : ℕ, φ.charOp ^ r =
      ((N : ℝ) ^ r) • cfc g φ.charOp + cfc (fun t => t ^ r * (1 - g t)) φ.charOp := fun r => by
    have hs := cfc_smul ((N : ℝ) ^ r) g φ.charOp hgc.continuousOn
    have ha : cfc (fun t => (N : ℝ) ^ r • g t + t ^ r * (1 - g t)) φ.charOp =
        cfc (fun t => (N : ℝ) ^ r • g t) φ.charOp + cfc (fun t => t ^ r * (1 - g t)) φ.charOp :=
      cfc_add (hf := by fun_prop) (hg := (hrest r).continuousOn)
    rw [← hs, ← ha, ← cfc_pow_id (R := ℝ) φ.charOp r]
    refine cfc_congr fun t ht => ?_
    rcases hg t ht with ⟨-, -, h⟩ | ⟨h, h'⟩
    · simp [h]
    · rw [h', ← h]
      simp
  by_cases hP : cfc g φ.charOp (φ.vec 1) = 0
  · refine Or.inl ⟨x₁, hx₁0, hx₁x₀, fun r => ?_⟩
    have hR : ‖cfc (fun t => t ^ r * (1 - g t)) φ.charOp‖ ≤ x₁ ^ r :=
      norm_cfc_le (pow_nonneg hx₁0 r) fun t ht => by
        rcases hg t ht with ⟨h0, h1, h⟩ | ⟨-, h⟩
        · simp only [h, sub_zero, mul_one, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
          exact pow_le_pow_left₀ h0 h1 r
        · simp [h, pow_nonneg hx₁0]
    have hm := φ.inner_charOp_pow r
    rw [hpow r, add_apply, smul_apply, hP, smul_zero, zero_add] at hm
    rw [← hm]
    calc _ ≤ ‖⟪φ.vec 1, cfc (fun t => t ^ r * (1 - g t)) φ.charOp (φ.vec 1)⟫_ℂ‖ :=
          Complex.re_le_norm _
      _ ≤ ‖φ.vec 1‖ * (‖cfc (fun t => t ^ r * (1 - g t)) φ.charOp‖ * ‖φ.vec 1‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ x₁ ^ r := by rw [φ.norm_vec_one]; simpa using hR
  · refine Or.inr (φ.counit_bound (ξ := cfc g φ.charOp (φ.vec 1)) ?_ ?_)
    · rw [← mul_apply_eq_comp, hTP, smul_apply]
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
    · rw [φ.inner_self_of_isStarProjection ⟨hPP, hPsa⟩]
      exact_mod_cast (pow_pos (norm_pos_iff.2 hP) 2).ne'

end HaarState

end MagicUnitary

end MaxQSub.General
