import MaxQSub.General.Cited.HaarState.Coefficients
import MaxQSub.General.Lists
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

namespace MaxQSub.General

open scoped ComplexOrder InnerProductSpace
open Filter Topology

variable {N : ℕ} {A : Type} [CStarAlgebra A]

structure IsState (ψ : A →ₗ[ℂ] ℂ) : Prop where
  one : ψ 1 = 1
  nonneg : ∀ x, 0 ≤ ψ (star x * x)

theorem IsState.map_star {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) (x : A) : ψ (star x) = star (ψ x) := by
  have h := map_star_mul_comm hψ.nonneg x 1
  simp only [star_one, one_mul, mul_one] at h
  rw [h, star_star]

theorem IsState.average {ψ₀ ψ₁ : A →ₗ[ℂ] ℂ} (h₀ : IsState ψ₀) (h₁ : IsState ψ₁) :
    IsState ((2⁻¹ : ℂ) • (ψ₀ + ψ₁)) where
  one := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, h₀.one, h₁.one]
    norm_num
  nonneg x := by
    simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    refine mul_nonneg ?_ (add_nonneg (h₀.nonneg x) (h₁.nonneg x))
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by norm_num)

theorem IsState.map_star_sub_mul {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) (x : A) (w : ℂ) :
    ψ (star (x - w • 1) * (x - w • 1)) = ψ (star x * x) - star w * ψ x - w * star (ψ x) +
      star w * w := by
  rw [star_sub, star_smul, star_one]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, 
    map_sub, map_smul, smul_eq_mul, hψ.map_star, hψ.one]
  ring

namespace MagicUnitary

variable (M : MagicUnitary N A)

abbrev Coords (N k : ℕ) := EuclideanSpace ℂ (words N k)

def applyWord (k : ℕ) (v : Coords N k) (I : words N k) : A := ∑ J, v J • M.coeff I J

theorem sum_coeff_mul_star_coeff_right {B : Type*} [CStarAlgebra B] (M : MagicUnitary N B)
    {j : ℕ} {I I' : Word N} (hI : I.length = j) (hI' : I'.length = j) :
    ∑ L ∈ words N j, M.coeff I L * star (M.coeff I' L) = if I = I' then 1 else 0 := by
  induction j generalizing I I' with
  | zero => simp [sum_words_zero, List.length_eq_zero_iff.1 hI, List.length_eq_zero_iff.1 hI', coeff]
  | succ j ih =>
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    obtain ⟨b, K, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I'.length)
    have hterm : ∀ l, ∑ L ∈ words N j, M.coeff (a :: I) (l :: L) * star (M.coeff (b :: K) (l :: L)) =
        M.u a l * (if I = K then 1 else 0) * M.u b l := fun l => by
      rw [← ih (by simpa using hI) (by simpa using hI'), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [coeff, coeff, star_mul, M.star_u]
      simp only [mul_assoc]
    rw [sum_words_succ, Finset.sum_congr rfl fun l _ => hterm l]
    by_cases hIK : I = K
    · subst hIK
      by_cases h : a = b
      · subst h
        simp [M.idem, M.row]
      · simp only [ite_true, mul_one, List.cons.injEq, h, false_and, ite_false]
        exact Finset.sum_eq_zero fun l _ => by
          rw [← M.star_u a l, ← M.star_u b l, ← star_mul, M.col_orth l (Ne.symm h), star_zero]
    · simp [hIK]

theorem sum_star_coeff_mul_coeff_coords {k : ℕ} (J J' : words N k) :
    ∑ I : words N k, star (M.coeff I J) * M.coeff I J' = if J = J' then 1 else 0 := by
  rw [Finset.sum_coe_sort (words N k) fun I => star (M.coeff I J) * M.coeff I J',
    M.sum_star_coeff_mul_coeff (mem_words.1 J.2) (mem_words.1 J'.2)]
  by_cases h : J = J'
  · subst h
    simp
  · simp only [h, ↓reduceIte, ite_eq_right_iff]
    exact fun e => absurd (Subtype.ext e) h

theorem sum_star_applyWord (k : ℕ) (v : Coords N k) :
    ∑ I, star (M.applyWord k v I) * M.applyWord k v I = (∑ J, star (v J) * v J) • 1 := by
  calc ∑ I, star (M.applyWord k v I) * M.applyWord k v I
      = ∑ J', ∑ J, (star (v J) * v J') • ∑ I : words N k, star (M.coeff I J) * M.coeff I J' := by
        simp only [applyWord, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
          smul_mul_smul_comm, Finset.smul_sum]
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun J _ => Finset.sum_comm
    _ = ∑ J', (star (v J') * v J') • (1 : A) := by
        refine Finset.sum_congr rfl fun J' _ => ?_
        simp only [M.sum_star_coeff_mul_coeff_coords, smul_ite, smul_zero]
        rw [Finset.sum_ite_eq']
        simp
    _ = _ := (Finset.sum_smul ..).symm

theorem sum_star_mul_self_coords {k : ℕ} (v : Coords N k) :
    ∑ I, star (v I) * v I = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
  rw [PiLp.inner_apply] at this
  simp only [RCLike.inner_apply] at this
  refine (Finset.sum_congr rfl fun I _ => ?_).trans (this.trans (by push_cast; rfl))
  rw [mul_comm]
  rfl

noncomputable def stateOp (ψ : A →ₗ[ℂ] ℂ) (k : ℕ) : Coords N k →L[ℂ] Coords N k :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 fun I => ψ (M.applyWord k v I)
      map_add' v w := by
        ext I
        simp [applyWord, add_smul, Finset.sum_add_distrib]
      map_smul' c v := by
        ext I
        simp [applyWord, Finset.mul_sum, mul_assoc] }

theorem stateOp_apply (ψ : A →ₗ[ℂ] ℂ) (k : ℕ) (v : Coords N k) (I : words N k) :
    M.stateOp ψ k v I = ψ (M.applyWord k v I) := rfl

theorem sum_state_star_applyWord {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {k : ℕ} (v : Coords N k) :
    ∑ I, ψ (star (M.applyWord k v I) * M.applyWord k v I) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [← map_sum, M.sum_star_applyWord, map_smul, hψ.one, smul_eq_mul, mul_one,
    sum_star_mul_self_coords]

theorem norm_stateOp_le {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {k : ℕ} (v : Coords N k) :
    ‖M.stateOp ψ k v‖ ≤ ‖v‖ := by
  have h0 : 0 ≤ ∑ I, ψ (star (M.applyWord k v I - M.stateOp ψ k v I • 1) *
      (M.applyWord k v I - M.stateOp ψ k v I • 1)) := Finset.sum_nonneg fun I _ => hψ.nonneg _
  simp only [hψ.map_star_sub_mul, stateOp_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    at h0
  have hT := sum_star_mul_self_coords (M.stateOp ψ k v)
  simp only [stateOp_apply] at hT
  have hT' : ∑ I, ψ (M.applyWord k v I) * star (ψ (M.applyWord k v I)) =
      ((‖M.stateOp ψ k v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hT]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [M.sum_state_star_applyWord hψ, hT, hT'] at h0
  have : (0 : ℂ) ≤ ((‖v‖ ^ 2 - ‖M.stateOp ψ k v‖ ^ 2 : ℝ) : ℂ) := by
    convert h0 using 1
    push_cast
    ring
  have := Complex.zero_le_real.1 this
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

def defect (k : ℕ) (v : Coords N k) (I : words N k) : A := M.applyWord k v I - v I • 1

theorem sum_defect {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {k : ℕ} (v : Coords N k) :
    ∑ I, ψ (star (M.defect k v I) * M.defect k v I) =
      ((‖v‖ ^ 2 : ℝ) : ℂ) - ⟪v, M.stateOp ψ k v⟫_ℂ - ⟪M.stateOp ψ k v, v⟫_ℂ +
        ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  simp only [defect, hψ.map_star_sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    M.sum_state_star_applyWord hψ, sum_star_mul_self_coords, PiLp.inner_apply,
    RCLike.inner_apply, stateOp_apply]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun I _ => mul_comm _ _

theorem stateOp_eq_self_iff {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {k : ℕ} (v : Coords N k) :
    M.stateOp ψ k v = v ↔ ∑ I, ψ (star (M.defect k v I) * M.defect k v I) = 0 := by
  rw [M.sum_defect hψ]
  constructor
  · intro h
    rw [h]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    have := sum_star_mul_self_coords v
    simp only [Complex.star_def] at this
    simp only [mul_comm ((starRingEnd ℂ) _)] at this ⊢
    rw [this]
    ring
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hsymm := inner_re_symm (𝕜 := ℂ) (M.stateOp ψ k v) v
    have hsq := norm_sub_sq (𝕜 := ℂ) (M.stateOp ψ k v) v
    simp only [RCLike.re_to_complex] at hsymm hsq
    have hle := M.norm_stateOp_le hψ v
    have : ‖M.stateOp ψ k v - v‖ ^ 2 ≤ 0 := by
      rw [hsq]
      nlinarith [norm_nonneg (M.stateOp ψ k v), norm_nonneg v]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (M.stateOp ψ k v - v)]))

def fixSub (k : ℕ) : Submodule ℂ (Coords N k) where
  carrier := {v | ∀ I, M.defect k v I = 0}
  zero_mem' I := by simp [defect, applyWord]
  add_mem' {v w} hv hw I := by
    have h := congrArg₂ (· + ·) (hv I) (hw I)
    simp only [defect, applyWord, add_zero] at h ⊢
    rw [← h]
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  smul_mem' c v hv I := by
    have h := congrArg (c • ·) (hv I)
    simp only [defect, applyWord, smul_zero, smul_sub, Finset.smul_sum, smul_smul] at h ⊢
    simpa only [PiLp.smul_apply, smul_eq_mul, smul_smul] using h

noncomputable def fixedOf (ψ : A →ₗ[ℂ] ℂ) (k : ℕ) : Submodule ℂ (Coords N k) :=
  LinearMap.ker ((M.stateOp ψ k : Coords N k →ₗ[ℂ] Coords N k) - LinearMap.id)

theorem mem_fixedOf {ψ : A →ₗ[ℂ] ℂ} {k : ℕ} {v : Coords N k} :
    v ∈ M.fixedOf ψ k ↔ M.stateOp ψ k v = v := by
  simp [fixedOf, sub_eq_zero]

theorem fixSub_le_fixedOf {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) (k : ℕ) :
    M.fixSub k ≤ M.fixedOf ψ k := fun v hv => by
  rw [mem_fixedOf, M.stateOp_eq_self_iff hψ]
  simp [show ∀ I, M.defect k v I = 0 from hv]

theorem mem_fixedOf_average {ψ₀ ψ₁ : A →ₗ[ℂ] ℂ} (h₀ : IsState ψ₀) (h₁ : IsState ψ₁) {k : ℕ}
    {v : Coords N k} :
    v ∈ M.fixedOf ((2⁻¹ : ℂ) • (ψ₀ + ψ₁)) k ↔ v ∈ M.fixedOf ψ₀ k ∧ v ∈ M.fixedOf ψ₁ k := by
  simp only [mem_fixedOf, M.stateOp_eq_self_iff (h₀.average h₁), M.stateOp_eq_self_iff h₀,
    M.stateOp_eq_self_iff h₁, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, mul_eq_zero, inv_eq_zero, two_ne_zero, false_or]
  exact add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun I _ => h₀.nonneg _)
    (Finset.sum_nonneg fun I _ => h₁.nonneg _)

theorem exists_state_not_mem_fixedOf {k : ℕ} {v : Coords N k} (hv : v ∉ M.fixSub k) :
    ∃ ψ, IsState ψ ∧ v ∉ M.fixedOf ψ k := by
  obtain ⟨I, hI⟩ : ∃ I, M.defect k v I ≠ 0 := by
    by_contra h
    push Not at h
    exact hv h
  obtain ⟨ψ, h1, hpos, hne⟩ := exists_state_ne_zero hI
  have hψ : IsState ψ := ⟨h1, hpos⟩
  refine ⟨ψ, hψ, fun hmem => hne ?_⟩
  rw [mem_fixedOf, M.stateOp_eq_self_iff hψ] at hmem
  exact (Finset.sum_eq_zero_iff_of_nonneg fun I _ => hψ.nonneg _).1 hmem I (Finset.mem_univ I)

theorem exists_good_state [Nontrivial A] (D : ℕ) :
    ∃ ψ, IsState ψ ∧ ∀ k ≤ D, M.fixedOf ψ k = M.fixSub k := by
  classical
  let μ : (A →ₗ[ℂ] ℂ) → ℕ := fun ψ =>
    ∑ k ∈ Finset.range (D + 1), Module.finrank ℂ (M.fixedOf ψ k)
  have hex : ∃ n, ∃ ψ, IsState ψ ∧ μ ψ = n := by
    obtain ⟨ψ, h1, hpos, -⟩ := exists_state_ne_zero (one_ne_zero (α := A))
    exact ⟨_, ψ, ⟨h1, hpos⟩, rfl⟩
  obtain ⟨ψ, hψ, hμ⟩ := Nat.find_spec hex
  refine ⟨ψ, hψ, fun k hk => le_antisymm ?_ (M.fixSub_le_fixedOf hψ k)⟩
  by_contra hle
  obtain ⟨v, hv, hvF⟩ := Set.not_subset.1 hle
  obtain ⟨ψ₁, hψ₁, hv₁⟩ := M.exists_state_not_mem_fixedOf hvF
  have hsub : ∀ j, M.fixedOf ((2⁻¹ : ℂ) • (ψ + ψ₁)) j ≤ M.fixedOf ψ j := fun j w hw =>
    ((M.mem_fixedOf_average hψ hψ₁).1 hw).1
  have hlt : M.fixedOf ((2⁻¹ : ℂ) • (ψ + ψ₁)) k < M.fixedOf ψ k :=
    lt_of_le_of_ne (hsub k) fun h => hv₁ ((M.mem_fixedOf_average hψ hψ₁).1 (h ▸ hv)).2
  have : μ ((2⁻¹ : ℂ) • (ψ + ψ₁)) < μ ψ :=
    Finset.sum_lt_sum (fun j _ => Submodule.finrank_mono (hsub j))
      ⟨k, Finset.mem_range.2 (by omega), Submodule.finrank_lt_finrank_of_lt hlt⟩
  exact Nat.find_min hex (hμ ▸ this) ⟨_, hψ.average hψ₁, rfl⟩

theorem opNorm_stateOp_le {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) (k : ℕ) : ‖M.stateOp ψ k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact M.norm_stateOp_le hψ v

theorem powerKernel_eq_iterate (ψ : A →ₗ[ℂ] ℂ) {k : ℕ} (m : ℕ) (I J : words N k) :
    M.powerKernel ψ m I J = ((M.stateOp ψ k)^[m] (EuclideanSpace.single J 1)) I := by
  induction m generalizing I with
  | zero =>
    simp only [powerKernel, diagKernel, Function.iterate_zero, id_eq, PiLp.single_apply,
      Subtype.ext_iff]
  | succ m ih =>
    rw [Function.iterate_succ_apply', stateOp_apply, applyWord, map_sum, powerKernel,
      kernelConv, mem_words.1 I.2, ← Finset.sum_coe_sort (words N k)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [ih K, map_smul, smul_eq_mul, mul_comm]
    rfl

noncomputable def avgKernel (ψ : A →ₗ[ℂ] ℂ) (n : ℕ) : Kernel N :=
  (n : ℂ)⁻¹ • ∑ m ∈ Finset.range n, M.powerKernel ψ m

theorem avgKernel_eq_birkhoff (ψ : A →ₗ[ℂ] ℂ) {k : ℕ} (n : ℕ) (I J : words N k) :
    M.avgKernel ψ n I J =
      birkhoffAverage ℂ (M.stateOp ψ k) id n (EuclideanSpace.single J 1) I := by
  simp only [avgKernel, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, M.powerKernel_eq_iterate]
  show _ = (EuclideanSpace.proj I : Coords N k →L[ℂ] ℂ)
    ((n : ℂ)⁻¹ • ∑ m ∈ Finset.range n, id ((M.stateOp ψ k)^[m] (EuclideanSpace.single J 1)))
  rw [map_smul, map_sum, smul_eq_mul]
  rfl

theorem kernelFunctional_avgKernel (ψ : A →ₗ[ℂ] ℂ) (n : ℕ) (f : Poly N) :
    kernelFunctional (M.avgKernel ψ n) f =
      (n : ℂ)⁻¹ * ∑ m ∈ Finset.range n, kernelFunctional (M.powerKernel ψ m) f := by
  simp [kernelFunctional, avgKernel, map_sum, map_smul, Finset.sum_apply]

variable (N) in
noncomputable def haarKernelAt (k : ℕ) (I J : Word N) : ℂ :=
  if h : I.length = k ∧ J.length = k then
    ((M.fixSub k).orthogonalProjectionOnto (EuclideanSpace.single ⟨J, mem_words.2 h.2⟩ 1) :
      Coords N k) ⟨I, mem_words.2 h.1⟩
  else 0

noncomputable def haarKernel : Kernel N := fun I J => M.haarKernelAt N I.length I J

theorem haarKernel_eq {k : ℕ} (I J : words N k) :
    M.haarKernel I J = ((M.fixSub k).orthogonalProjectionOnto (EuclideanSpace.single J 1) :
      Coords N k) I := by
  obtain ⟨I, hI⟩ := I
  obtain ⟨J, hJ⟩ := J
  have hI' := mem_words.1 hI
  subst hI'
  simp [haarKernel, haarKernelAt, mem_words.1 hJ]

theorem tendsto_avgKernel {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {k : ℕ}
    (hgood : M.fixedOf ψ k = M.fixSub k) (I J : words N k) :
    Tendsto (fun n => M.avgKernel ψ n I J) atTop (𝓝 (M.haarKernel I J)) := by
  have hlim := (M.stateOp ψ k).tendsto_birkhoffAverage_orthogonalProjection
    (M.opNorm_stateOp_le hψ k) (EuclideanSpace.single J 1)
  have hK : LinearMap.eqLocus (M.stateOp ψ k : Coords N k →ₗ[ℂ] Coords N k)
      ((1 : Coords N k →L[ℂ] Coords N k) : Coords N k →ₗ[ℂ] Coords N k) = M.fixSub k := by
    rw [← hgood]
    ext v
    rw [LinearMap.mem_eqLocus, mem_fixedOf]
    rfl
  have key : ∀ (K : Submodule ℂ (Coords N k)) [K.HasOrthogonalProjection] (x : Coords N k),
      K = M.fixSub k → (K.orthogonalProjectionOnto x : Coords N k) =
        (M.fixSub k).orthogonalProjectionOnto x := by
    rintro K _ x rfl
    rfl
  rw [key _ _ hK] at hlim
  have hcoord := ((EuclideanSpace.proj I : Coords N k →L[ℂ] ℂ).continuous.tendsto _).comp hlim
  simp only [Function.comp_def] at hcoord
  simp only [M.avgKernel_eq_birkhoff, M.haarKernel_eq]
  exact hcoord

variable (N) in
def lowSpan (D : ℕ) : Submodule ℂ (Poly N) :=
  Submodule.span ℂ {g | ∃ I J : Word N, I.length ≤ D ∧ g = monomial I J}

theorem lowSpan_mono {D D' : ℕ} (h : D ≤ D') : lowSpan N D ≤ lowSpan N D' :=
  Submodule.span_mono fun _ ⟨I, J, hI, hg⟩ => ⟨I, J, hI.trans h, hg⟩

theorem mul_mem_lowSpan {D D' : ℕ} {f g : Poly N} (hf : f ∈ lowSpan N D) (hg : g ∈ lowSpan N D') :
    f * g ∈ lowSpan N (D + D') := by
  have := Submodule.mul_mem_mul hf hg
  rw [lowSpan, lowSpan, Submodule.span_mul_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨I, J, hI, rfl⟩, _, ⟨I', J', hI', rfl⟩, rfl⟩
  show monomial I J * monomial I' J' ∈ lowSpan N (D + D')
  by_cases h : I.length = J.length
  · rw [← monomial_append h]
    exact Submodule.subset_span ⟨I ++ I', J ++ J', by simp; omega, rfl⟩
  · rw [monomial_of_length_ne h, zero_mul]
    exact zero_mem _

theorem exists_mem_lowSpan (f : Poly N) : ∃ D, f ∈ lowSpan N D := by
  induction f using FreeAlgebra.induction with
  | grade0 c =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, show (1 : Poly N) = monomial [] [] from rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], [], le_rfl, rfl⟩)
  | grade1 x => exact ⟨1, Submodule.subset_span ⟨[x.1], [x.2], le_rfl, by simp [monomial]⟩⟩
  | mul f g hf hg =>
    obtain ⟨D, hD⟩ := hf
    obtain ⟨D', hD'⟩ := hg
    exact ⟨D + D', mul_mem_lowSpan hD hD'⟩
  | add f g hf hg =>
    obtain ⟨D, hD⟩ := hf
    obtain ⟨D', hD'⟩ := hg
    exact ⟨max D D', add_mem (lowSpan_mono (le_max_left _ _) hD)
      (lowSpan_mono (le_max_right _ _) hD')⟩

theorem tendsto_kernelFunctional {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {D : ℕ}
    (hgood : ∀ k ≤ D, M.fixedOf ψ k = M.fixSub k) {f : Poly N} (hf : f ∈ lowSpan N D) :
    Tendsto (fun n => kernelFunctional (M.avgKernel ψ n) f) atTop
      (𝓝 (kernelFunctional M.haarKernel f)) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨I, J, hI, rfl⟩ := hg
    by_cases h : I.length = J.length
    · simp only [kernelFunctional_monomial _ h]
      have := M.tendsto_avgKernel hψ (hgood I.length hI) ⟨I, mem_words.2 rfl⟩
        ⟨J, mem_words.2 h.symm⟩
      exact this
    · simp only [monomial_of_length_ne h, map_zero]
      exact tendsto_const_nhds
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add f g _ _ hf hg => simp only [map_add]; exact hf.add hg
  | smul c f _ hf => simp only [map_smul, smul_eq_mul]; exact hf.const_mul c

theorem coeff_of_length_ne {I J : Word N} (h : I.length ≠ J.length) : M.coeff I J = 0 := by
  rw [← M.eval_monomial, monomial_of_length_ne h, map_zero]

theorem mem_fixSub_zero (v : Coords N 0) : v ∈ M.fixSub 0 := by
  rintro ⟨I, hI⟩
  have hI0 : I = [] := List.length_eq_zero_iff.1 (mem_words.1 hI)
  subst hI0
  have hsub : ∀ J : words N 0, J = ⟨[], hI⟩ := fun J =>
    Subtype.ext (List.length_eq_zero_iff.1 (mem_words.1 J.2))
  rw [defect, applyWord, Fintype.sum_eq_single ⟨[], hI⟩ fun J hJ => absurd (hsub J) hJ]
  simp [coeff]

theorem star_eval_mul_eval {s : Finset (Word N × Word N)} {c : Word N × Word N → ℂ}
    (hlen : ∀ p ∈ s, p.1.length = p.2.length) :
    star (M.eval (∑ p ∈ s, c p • monomial p.1 p.2)) * M.eval (∑ p ∈ s, c p • monomial p.1 p.2) =
      ∑ p ∈ s, ∑ q ∈ s, (star (c p) * c q) • M.coeff (p.1.reverse ++ q.1) (p.2.reverse ++ q.2) := by
  simp only [map_sum, map_smul, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_smul_comm, M.eval_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_
  rw [M.coeff_append (by simp [hlen q hq]), ← M.star_coeff (hlen q hq)]

theorem exists_star_mul (f : Poly N) : ∃ g : Poly N, M.eval g = star (M.eval f) * M.eval f ∧
    ∀ X : Kernel N, IsPositiveKernel X → 0 ≤ kernelFunctional X g := by
  obtain ⟨s, c, hlen, rfl⟩ := exists_monomial_sum f
  refine ⟨∑ p ∈ s, ∑ q ∈ s, (star (c p) * c q) • monomial (p.1.reverse ++ q.1)
    (p.2.reverse ++ q.2), ?_, fun X hX => ?_⟩
  · rw [M.star_eval_mul_eval hlen]
    simp [map_sum, map_smul, M.eval_monomial]
  · have hG := (hX (fun x : s => x.1.1) (fun x : s => x.1.2) fun x => hlen x.1 x.2)
      |>.dotProduct_mulVec_nonneg (fun x : s => c x.1)
    convert hG using 1
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum,
      Pi.star_apply]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [kernelFunctional_monomial _ (by simp [hlen p.1 p.2, hlen q.1 q.2])]
    simp only [wordGram]
    ring

end MagicUnitary

theorem MagicUnitary.woronowicz_1987_theorem_4_2_haarState (M : MagicUnitary N A)
    (hΔ : M.HasCoproduct) (hS : M.ContainsSym) : Nonempty M.HaarState := by
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := hS 1 (Subsingleton.elim _ _) 1
    simp at this
  have hvan : ∀ f, M.eval f = 0 → kernelFunctional M.haarKernel f = 0 := by
    intro f hf
    obtain ⟨D, hD⟩ := exists_mem_lowSpan f
    obtain ⟨ψ, hψ, hgood⟩ := M.exists_good_state D
    have hlim := M.tendsto_kernelFunctional hψ hgood hD
    have hzero : ∀ n, kernelFunctional (M.avgKernel ψ n) f = 0 := fun n => by
      rw [M.kernelFunctional_avgKernel]
      simp [M.kernelFunctional_powerKernel_eq_zero hΔ hS ψ _ hf]
    simp only [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨ω, hω⟩ := M.exists_extend_eval _ hvan
  have hinv : ∀ n : ℕ, (0 : ℂ) ≤ (n : ℂ)⁻¹ := fun n => by
    rw [show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by positivity)
  refine ⟨⟨ω, ?_, fun f => ?_, fun k J I hI => ?_⟩⟩
  · have h0 := M.haarKernel_eq (⟨[], mem_words.2 rfl⟩ : words N 0) ⟨[], mem_words.2 rfl⟩
    simp only at h0
    rw [← map_one M.eval, hω, show (1 : Poly N) = monomial [] [] from rfl,
      kernelFunctional_monomial _ rfl, h0,
      show (EuclideanSpace.single (⟨[], mem_words.2 rfl⟩ : words N 0) (1 : ℂ) : Coords N 0) =
        ((⟨_, M.mem_fixSub_zero _⟩ : M.fixSub 0) : Coords N 0) from rfl,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    simp
  · obtain ⟨g, hg, hpos⟩ := M.exists_star_mul f
    rw [← hg, hω]
    obtain ⟨D, hD⟩ := exists_mem_lowSpan g
    obtain ⟨ψ, hψ, hgood⟩ := M.exists_good_state D
    refine ge_of_tendsto' (M.tendsto_kernelFunctional hψ hgood hD) fun n => ?_
    rw [M.kernelFunctional_avgKernel]
    exact mul_nonneg (hinv n) (Finset.sum_nonneg fun m _ =>
      hpos _ (M.isPositiveKernel_powerKernel hψ.nonneg m))
  · beta_reduce
    have hz : ∀ I' : Word N, ω (M.coeff I' J) = kernelFunctional M.haarKernel (monomial I' J) :=
      fun I' => by rw [← M.eval_monomial, hω]
    by_cases hJ : J.length = k
    · set p : Coords N k := ((M.fixSub k).orthogonalProjectionOnto
        (EuclideanSpace.single ⟨J, mem_words.2 hJ⟩ 1) : Coords N k)
      have hp : p ∈ M.fixSub k := ((M.fixSub k).orthogonalProjectionOnto _).2
      have hval : ∀ I' : words N k, ω (M.coeff I' J) = p I' := fun I' => by
        rw [hz, kernelFunctional_monomial _ ((mem_words.1 I'.2).trans hJ.symm),
          show J = (⟨J, mem_words.2 hJ⟩ : words N k).1 from rfl, M.haarKernel_eq]
      have := hp ⟨I, mem_words.2 hI⟩
      simp only [defect, applyWord, sub_eq_zero] at this
      rw [← Finset.sum_coe_sort (words N k), show ω (M.coeff I J) =
        ω (M.coeff (⟨I, mem_words.2 hI⟩ : words N k).1 J) from rfl, hval, ← this]
      exact Finset.sum_congr rfl fun J' _ => by rw [hval]
    · have hzero : ∀ I' : Word N, I'.length = k → ω (M.coeff I' J) = 0 := fun I' hI' => by
        rw [M.coeff_of_length_ne (by omega), map_zero]
      rw [hzero I hI, zero_smul]
      exact Finset.sum_eq_zero fun J' hJ' => by rw [hzero J' (mem_words.1 hJ'), zero_smul]

end MaxQSub.General
