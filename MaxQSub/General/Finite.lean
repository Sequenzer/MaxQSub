import MaxQSub.General.Spectral
import MaxQSub.General.Cited
import MaxQSub.General.FiniteExclusion
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Trace

namespace MaxQSub.General

open Polynomial
open scoped InnerProductSpace ComplexOrder

section Integrality

variable {n : ℕ} (s : Fin n → ℝ)

theorem esymm_mem_fieldRange (hp : ∀ r, ∃ q : ℤ, ∑ i, s i ^ r = q) (k : ℕ) :
    (Finset.univ.val.map s).esymm k ∈ (algebraMap ℚ ℝ).fieldRange := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h := congrArg (MvPolynomial.aeval s) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
    have hsum : (-1) ^ (k + 1) * ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * (Finset.univ.val.map s).esymm a.1 * ∑ i, s i ^ a.2 ∈
          (algebraMap ℚ ℝ).fieldRange := by
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha => ?_)
      obtain ⟨q, hq⟩ := hp a.2
      refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _)
        (ih a.1 (Finset.mem_filter.1 ha).2)) ?_
      rw [hq]
      exact ⟨q, by simp⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    rw [← h] at hsum
    have hk' : ((k : ℝ))⁻¹ ∈ (algebraMap ℚ ℝ).fieldRange := ⟨(k : ℚ)⁻¹, by simp⟩
    simpa [hk.ne'] using mul_mem hk' hsum

theorem exists_int_esymm (hp : ∀ r, ∃ q : ℤ, ∑ i, s i ^ r = q) (hint : ∀ i, IsIntegral ℤ (s i))
    (k : ℕ) : ∃ q : ℤ, (Finset.univ.val.map s).esymm k = q := by
  obtain ⟨q, hq⟩ := esymm_mem_fieldRange s hp k
  have hmem : (Finset.univ.val.map s).esymm k ∈ integralClosure ℤ ℝ := by
    rw [Multiset.esymm]
    refine Subalgebra.multiset_sum_mem _ fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    refine Subalgebra.multiset_prod_mem _ fun y hy => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)
    exact hint i
  rw [← hq] at hmem
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (isIntegral_algebraMap_iff.1 hmem)
  exact ⟨z, by rw [← hq, ← hz]; simp⟩

theorem exists_int_charpoly (hp : ∀ r, ∃ q : ℤ, ∑ i, s i ^ r = q)
    (hint : ∀ i, IsIntegral ℤ (s i)) : ∃ P : ℤ[X], P.map (Int.castRingHom ℝ) =
      ((Finset.univ.val.map s).map fun a => X - C a).prod := by
  have hlift : ((Finset.univ.val.map s).map fun a => X - C a).prod ∈ lifts (Int.castRingHom ℝ) := by
    refine (lifts_iff_coeff_lifts _).2 fun j => ?_
    rcases le_or_gt j (Multiset.card (Finset.univ.val.map s)) with hj | hj
    · rw [Multiset.prod_X_sub_C_coeff _ hj]
      obtain ⟨q, hq⟩ := exists_int_esymm s hp hint (Multiset.card (Finset.univ.val.map s) - j)
      exact ⟨(-1) ^ (Multiset.card (Finset.univ.val.map s) - j) * q, by rw [hq]; simp⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]
      exact ⟨0, by simp⟩
  obtain ⟨P, hP⟩ := hlift
  exact ⟨P, hP⟩

end Integrality

variable {A : Type} [CStarAlgebra A]

namespace MagicUnitary

variable {N : ℕ} {M : MagicUnitary N A}

theorem star_character : star M.character = M.character := by
  simp [character, star_sum, M.star_u]

variable (M) in
def powerSpan : Submodule ℤ A := Submodule.span ℤ (Set.range (M.character ^ ·))

theorem star_of_mem_powerSpan {a : A} (ha : a ∈ M.powerSpan) : star a = a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    simp [star_pow, star_character]
  | zero => simp
  | add x y _ _ hx hy => rw [star_add, hx, hy]
  | smul c x _ hx => rw [star_zsmul, hx]

theorem mem_range_of_mem_powerSpan {a : A} (ha : a ∈ M.powerSpan) : a ∈ M.eval.range := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact pow_mem (M.eval.mem_range.2 ⟨_, M.eval_character⟩) r
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact zsmul_mem hx c

theorem adjoin_toSubmodule : Subalgebra.toSubmodule (Algebra.adjoin ℤ {M.character}) =
    M.powerSpan := by
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers, powerSpan]

namespace HaarState

variable (φ : M.HaarState)

theorem exists_int_of_mem_powerSpan {a b : A} (ha : a ∈ M.powerSpan) (hb : b ∈ M.powerSpan) :
    ∃ q : ℤ, φ.h (a * b) = q := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact ⟨Module.finrank ℂ (M.fixedSpace (i + j)), by
        rw [← pow_add, φ.moment_eq]
        simp⟩
    | zero => exact ⟨0, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨q, hq⟩ := hy
      obtain ⟨q', hq'⟩ := hy'
      exact ⟨q + q', by rw [mul_add, map_add, hq, hq']; push_cast; ring⟩
    | smul c y _ hy =>
      obtain ⟨q, hq⟩ := hy
      exact ⟨c * q, by rw [mul_smul_comm, map_zsmul, hq]; push_cast; ring⟩
  | zero => exact ⟨0, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨q, hq⟩ := hx
    obtain ⟨q', hq'⟩ := hx'
    exact ⟨q + q', by rw [add_mul, map_add, hq, hq']; push_cast; ring⟩
  | smul c x _ hx =>
    obtain ⟨q, hq⟩ := hx
    exact ⟨c * q, by rw [smul_mul_assoc, map_zsmul, hq]; push_cast; ring⟩

theorem one_le_norm_of_mem_powerSpan (hφ : φ.IsFaithful) {a : A} (ha : a ∈ M.powerSpan) (h0 : a ≠ 0) :
    1 ≤ ‖φ.h (star a * a)‖ := by
  obtain ⟨q, hq⟩ := φ.exists_int_of_mem_powerSpan ha ha
  have hq0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := M.mem_range_of_mem_powerSpan ha
    change M.eval f = a at hf
    subst hf
    exact h0 (hφ f (by rw [star_of_mem_powerSpan ha]; exact_mod_cast hq))
  rw [star_of_mem_powerSpan ha, hq, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hq0

end HaarState

variable (M) in
noncomputable abbrev rangeSpace : Submodule ℂ A := Subalgebra.toSubmodule M.eval.range

variable (M) in
noncomputable def powerLattice : Submodule ℤ (M.rangeSpace) :=
  Submodule.span ℤ (Set.range fun r : ℕ => (⟨M.character ^ r,
    pow_mem (M.eval.mem_range.2 ⟨_, M.eval_character⟩) r⟩ : M.rangeSpace))

theorem mem_powerSpan_of_mem_powerLattice {x : M.rangeSpace} (hx : x ∈ M.powerLattice) :
    (x : A) ∈ M.powerSpan := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, rfl⟩ := hy
    exact Submodule.subset_span ⟨r, rfl⟩
  | zero => exact zero_mem _
  | add y y' _ _ hy hy' => exact add_mem hy hy'
  | smul c y _ hy => exact zsmul_mem hy c

theorem map_powerLattice :
    M.powerLattice.map (M.rangeSpace.subtype.restrictScalars ℤ) = M.powerSpan := by
  rw [powerLattice, Submodule.map_span, ← Set.range_comp]
  rfl

section Finite

variable [FiniteDimensional ℂ M.eval.range]

instance : FiniteDimensional ℂ M.rangeSpace :=
  Module.Finite.equiv (Subalgebra.toSubmoduleEquiv M.eval.range).symm

theorem HaarState.exists_bound (φ : M.HaarState) :
    ∃ K > 0, ∀ a ∈ M.eval.range, ‖φ.h a‖ ≤ K * ‖a‖ := by
  let g := LinearMap.toContinuousLinearMap (φ.h ∘ₗ M.rangeSpace.subtype)
  refine ⟨‖g‖ + 1, by positivity, fun a ha => ?_⟩
  have hnorm : ‖(⟨a, ha⟩ : M.rangeSpace)‖ = ‖a‖ := rfl
  calc ‖φ.h a‖ = ‖g ⟨a, ha⟩‖ := rfl
    _ ≤ ‖g‖ * ‖(⟨a, ha⟩ : M.rangeSpace)‖ := g.le_opNorm _
    _ ≤ (‖g‖ + 1) * ‖a‖ := by
      rw [hnorm]
      gcongr
      linarith

theorem HaarState.discreteTopology (φ : M.HaarState) (hφ : φ.IsFaithful) :
    DiscreteTopology M.powerLattice := by
  obtain ⟨K, hK, hbound⟩ := φ.exists_bound
  refine DiscreteTopology.of_forall_le_norm (r := min 1 K⁻¹) (by positivity) fun x hx => ?_
  have hxA := mem_powerSpan_of_mem_powerLattice x.2
  have ha0 : ((x : M.rangeSpace) : A) ≠ 0 := fun h => hx (Subtype.ext (Subtype.ext h))
  have hmem := M.mem_range_of_mem_powerSpan hxA
  have h1 := φ.one_le_norm_of_mem_powerSpan hφ hxA ha0
  have h2 := hbound (star ((x : M.rangeSpace) : A) * ((x : M.rangeSpace) : A))
    (mul_mem (by rwa [star_of_mem_powerSpan hxA]) hmem)
  rw [CStarRing.norm_star_mul_self] at h2
  change min 1 K⁻¹ ≤ ‖((x : M.rangeSpace) : A)‖
  rcases le_or_gt 1 ‖((x : M.rangeSpace) : A)‖ with h | h
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans ?_
    rw [inv_le_iff_one_le_mul₀ hK]
    nlinarith [norm_nonneg ((x : M.rangeSpace) : A)]

theorem HaarState.isIntegral_character (φ : M.HaarState) (hφ : φ.IsFaithful) :
    IsIntegral ℤ M.character := by
  have := φ.discreteTopology hφ
  have hfg : (Subalgebra.toSubmodule (Algebra.adjoin ℤ {M.character})).FG := by
    rw [adjoin_toSubmodule, ← map_powerLattice]
    exact (Module.Finite.iff_fg.1 inferInstance).map _
  exact IsIntegral.of_mem_of_fg _ hfg _ (Algebra.self_mem_adjoin_singleton ℤ _)

end Finite

section Eigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem pow_apply_of_eigen {T : E →L[ℂ] E} {v : E} {μ : ℂ} (h : T v = μ • v) (r : ℕ) :
    (T ^ r) v = μ ^ r • v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    change T ((T ^ r) v) = _
    rw [ih, map_smul, h, smul_smul, ← pow_succ]

theorem aeval_apply_of_eigen {T : E →L[ℂ] E} {v : E} {μ : ℝ} (h : T v = (μ : ℂ) • v) (q : ℤ[X]) :
    aeval T q v = ((aeval μ q : ℝ) : ℂ) • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial]
    simp [pow_apply_of_eigen h, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, mul_comm]

end Eigen

namespace HaarState

variable (φ : M.HaarState)

noncomputable def pre (a : M.eval.range) : Poly N := (M.eval.mem_range.1 a.2).choose

theorem eval_pre (a : M.eval.range) : M.eval (pre a) = a := (M.eval.mem_range.1 a.2).choose_spec

noncomputable def rangeVec : M.eval.range →ₗ[ℂ] φ.L2 where
  toFun a := φ.vec (pre a)
  map_add' a b := by
    rw [← map_add]
    exact φ.vec_congr (by rw [map_add, eval_pre, eval_pre, eval_pre]; rfl)
  map_smul' c a := by
    rw [← map_smul]
    exact φ.vec_congr (by rw [map_smul, eval_pre, eval_pre]; rfl)

theorem rangeVec_eval (f : Poly N) : φ.rangeVec ⟨M.eval f, M.eval.mem_range_self f⟩ = φ.vec f :=
  φ.vec_congr (eval_pre _)

theorem rangeVec_mul (p : Poly N) (a : M.eval.range) :
    φ.rangeVec (⟨M.eval p, M.eval.mem_range_self p⟩ * a) = φ.op p (φ.rangeVec a) := by
  change φ.vec (pre _) = φ.op p (φ.vec (pre a))
  rw [φ.op_vec]
  exact φ.vec_congr (by rw [eval_pre, map_mul, eval_pre]; rfl)

theorem rangeVec_injective (hφ : φ.IsFaithful) : Function.Injective φ.rangeVec := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have hre : (φ.h (star (M.eval (pre a)) * M.eval (pre a))).re = 0 := by
    rw [← φ.norm_vec_sq, show φ.vec (pre a) = 0 from ha]
    simp
  have h0 : φ.h (star (M.eval (pre a)) * M.eval (pre a)) = 0 :=
    Complex.ext hre (Complex.le_def.1 (φ.nonneg (pre a))).2.symm
  exact Subtype.ext ((eval_pre a).symm.trans (hφ _ h0))

theorem rangeVec_surjective [FiniteDimensional ℂ M.eval.range] :
    Function.Surjective φ.rangeVec := by
  have hclosed : IsClosed (LinearMap.range φ.rangeVec : Set φ.L2) :=
    Submodule.isClosed_of_finiteDimensional _
  have hsub : Set.range φ.embed ⊆ LinearMap.range φ.rangeVec := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, φ.rangeVec_eval p⟩
  exact fun y => hclosed.closure_subset_iff.2 hsub (φ.denseRange_embed y)

variable [FiniteDimensional ℂ M.eval.range]

noncomputable def rangeEquiv (hφ : φ.IsFaithful) : M.eval.range ≃ₗ[ℂ] φ.L2 :=
  LinearEquiv.ofBijective φ.rangeVec ⟨φ.rangeVec_injective hφ, φ.rangeVec_surjective⟩

theorem trace_mulLeft (hφ : φ.IsFaithful) (p : Poly N) :
    LinearMap.trace ℂ M.eval.range (LinearMap.mulLeft ℂ ⟨M.eval p, M.eval.mem_range_self p⟩) =
      LinearMap.trace ℂ φ.L2 (φ.op p) := by
  rw [← LinearMap.trace_conj' _ (φ.rangeEquiv hφ)]
  congr 1
  ext y
  obtain ⟨a, rfl⟩ := (φ.rangeEquiv hφ).surjective y
  simp only [LinearEquiv.conj_apply, rangeEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply,
    ContinuousLinearMap.coe_coe]
  exact φ.rangeVec_mul p a

end HaarState

theorem not_counit_bounded (M : MagicUnitary 6 A) {k : ℕ} (hk : 7 ≤ k) {z : Word 6 → ℂ}
    (hz : M.IsFirstDifference k z) (φ : M.HaarState) :
    ¬ ∃ C, ∀ f, ‖(perm 1).eval f‖ ^ 2 ≤ C * (φ.h (star (M.eval f) * M.eval f)).re := by
  rintro ⟨C, hC⟩
  have := neshveyevTuset_2013_theorem_1_4_3_finite φ hC
  have hφ := woronowicz_1987_haarState_faithful φ
  have : FiniteDimensional ℂ φ.L2 := (φ.rangeEquiv hφ).finiteDimensional
  have hd : Module.finrank ℂ M.eval.range = Module.finrank ℂ φ.L2 := (φ.rangeEquiv hφ).finrank_eq
  have hT := (ContinuousLinearMap.nonneg_iff_isPositive.1 φ.charOp_nonneg).toLinearMap
  obtain ⟨d, hdd⟩ : ∃ d, Module.finrank ℂ φ.L2 = d := ⟨_, rfl⟩
  have heigen : ∀ i, φ.charOp (hT.isSymmetric.eigenvectorBasis hdd i) =
      (hT.isSymmetric.eigenvalues hdd i : ℂ) • hT.isSymmetric.eigenvectorBasis hdd i :=
    hT.isSymmetric.apply_eigenvectorBasis hdd
  have hnn := hT.nonneg_eigenvalues hdd
  generalize hT.isSymmetric.eigenvectorBasis hdd = b at heigen
  generalize hT.isSymmetric.eigenvalues hdd = s at heigen hnn
  rw [hdd] at hd
  have hpow : ∀ r, ∑ i, s i ^ r = d * Module.finrank ℂ (M.fixedSpace r) := by
    intro r
    have hvd := vanDaele_1997_theorem_2_2_regularTrace φ
      ⟨M.eval ((∑ a, FreeAlgebra.ι ℂ (a, a)) ^ r), M.eval.mem_range_self _⟩
    have hop : φ.op ((∑ a, FreeAlgebra.ι ℂ (a, a)) ^ r) = φ.charOp ^ r := map_pow φ.op _ r
    have htr : LinearMap.trace ℂ φ.L2 (φ.charOp ^ r : φ.L2 →L[ℂ] φ.L2) = ∑ i, (s i : ℂ) ^ r := by
      rw [LinearMap.trace_eq_sum_inner _ b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.coe_coe, pow_apply_of_eigen (heigen i), inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    rw [φ.trace_mulLeft hφ, hop, htr, hd] at hvd
    change (d : ℂ) * φ.h (M.eval _) = _ at hvd
    rw [map_pow, M.eval_character, φ.moment_eq] at hvd
    exact_mod_cast hvd.symm
  have hint : ∀ i, IsIntegral ℤ (s i) := by
    obtain ⟨P, hPm, hP0⟩ := φ.isIntegral_character hφ
    rw [← aeval_def] at hP0
    have h1 := Polynomial.aeval_algHom_apply (M.eval.restrictScalars ℤ) (∑ a, FreeAlgebra.ι ℂ (a, a)) P
    have h2 := Polynomial.aeval_algHom_apply (φ.op.restrictScalars ℤ) (∑ a, FreeAlgebra.ι ℂ (a, a)) P
    rw [AlgHom.coe_restrictScalars', M.eval_character, hP0] at h1
    rw [AlgHom.coe_restrictScalars', φ.op_congr (h1.symm.trans (map_zero _).symm), map_zero] at h2
    intro i
    have h3 := aeval_apply_of_eigen (heigen i) P
    rw [show φ.op (∑ a, FreeAlgebra.ι ℂ (a, a)) = φ.charOp from rfl] at h2
    rw [h2, zero_apply, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at h3
    exact ⟨P, hPm, by rw [← aeval_def]; exact h3.resolve_right (b.orthonormal.ne_zero i)⟩
  obtain ⟨P, hP⟩ := exists_int_charpoly s
    (fun r => ⟨d * Module.finrank ℂ (M.fixedSpace r), by rw [hpow]; push_cast; ring⟩) hint
  have hcat : ∀ r, 1 ≤ r → r ≤ 6 → ∑ i, s i ^ r = catalan r * d := fun r _ hr => by
    rw [hpow, hz.fixedSpace_eq (by omega),
      banicaCollins_2007_proposition_4_1_catalan (N := 6) (by norm_num) r, mul_comm]
  have hsum : ∀ r, ((Finset.univ.val.map s).map fun a : ℝ => a ^ r).sum = ∑ i, s i ^ r :=
    fun r => by rw [Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  have hcard : ((Finset.univ.val.map s).card : ℝ) = d := by simp
  have : Nontrivial φ.L2 := ⟨⟨φ.vec 1, 0, fun h => by simpa [h] using φ.norm_vec_one⟩⟩
  have hc : catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 := by
    simp only [catalan_eq_centralBinom_div, Nat.centralBinom]
    decide
  refine no_integral_spectrum hP (fun a ha => ?_) (by simpa [← hdd] using Module.finrank_pos)
    ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact hnn i
  · have h := hsum 1
    simp only [pow_one, Multiset.map_id'] at h
    have h' := hcat 1 le_rfl (by norm_num)
    simp only [pow_one, catalan_one, Nat.cast_one, one_mul] at h'
    rw [h, h', hcard]
  · rw [hsum, hcat 2 (by norm_num) (by norm_num), hcard, hc.1]; norm_num
  · rw [hsum, hcat 3 (by norm_num) (by norm_num), hcard, hc.2.1]; norm_num
  · rw [hsum, hcat 4 (by norm_num) (by norm_num), hcard, hc.2.2.1]; norm_num
  · rw [hsum, hcat 5 (by norm_num) (by norm_num), hcard, hc.2.2.2.1]; norm_num
  · rw [hsum, hcat 6 (by norm_num) le_rfl, hcard, hc.2.2.2.2]; norm_num

end MagicUnitary

end MaxQSub.General
