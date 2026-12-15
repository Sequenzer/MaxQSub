import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Star.StarProjection
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order

namespace MaxQSub.General

open Matrix Polynomial

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

def IsMinimalIn (S : Subalgebra ℂ (Matrix n n ℂ)) (p : Matrix n n ℂ) : Prop :=
  p ≠ 0 ∧ ∀ e ∈ S, IsStarProjection e → p * e = e → e = 0 ∨ e = p

theorem aeval_real_mem {S : Subalgebra ℂ (Matrix n n ℂ)} {y : Matrix n n ℂ} (hy : y ∈ S)
    (P : ℝ[X]) : aeval y P ∈ S := by
  rw [← aeval_map_algebraMap ℂ]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (aeval_mem_adjoin_singleton ℂ y)

theorem spectrum_finite {y : Matrix n n ℂ} (hyh : IsSelfAdjoint y) : (spectrum ℝ y).Finite := by
  rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues (hyh : y.IsHermitian)]
  exact Set.finite_range _

theorem cfc_mem {S : Subalgebra ℂ (Matrix n n ℂ)} {y : Matrix n n ℂ} (hy : y ∈ S)
    (hyh : IsSelfAdjoint y) (f : ℝ → ℝ) : cfc f y ∈ S := by
  have hfin := spectrum_finite hyh
  have hP : cfc f y = cfc (Lagrange.interpolate hfin.toFinset id (fun x => f x)).eval y :=
    cfc_congr fun x hx =>
      (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (hfin.mem_toFinset.2 hx)).symm
  rw [hP, cfc_polynomial _ _ hyh]
  exact aeval_real_mem hy _

theorem eq_smul_of_selfAdjoint {S : Subalgebra ℂ (Matrix n n ℂ)} {p y : Matrix n n ℂ}
    (hpS : p ∈ S) (hp : IsStarProjection p) (hmin : IsMinimalIn S p) (hy : y ∈ S)
    (hyh : IsSelfAdjoint y) (hpy : p * y = y) (hyp : y * p = y) : ∃ c : ℂ, y = c • p := by
  have hfin := spectrum_finite hyh
  have hcont : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ y) := fun f => hfin.continuousOn f
  let ind : ℝ → ℝ → ℝ := fun t x => if x = t then 1 else 0
  let E : ℝ → Matrix n n ℂ := fun t => cfc (ind t) y
  have hyC : y ∈ Subalgebra.centralizer ℂ {p} := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro g rfl
    rw [hpy, hyp]
  have hcomm : ∀ t, p * E t = E t * p := fun t => by
    have := (Subalgebra.mem_centralizer_iff ℂ).1 (cfc_mem hyC hyh (ind t)) p rfl
    exact this
  have hidem : ∀ t, E t * E t = E t := fun t => by
    rw [← cfc_mul _ _ _ (hcont _) (hcont _)]
    congr 1
    funext x
    simp only [ind]
    split_ifs <;> simp
  have hproj : ∀ t, IsStarProjection (p * E t) := fun t => by
    refine ⟨?_, ?_⟩
    · show p * E t * (p * E t) = p * E t
      rw [mul_assoc, ← mul_assoc (E t), ← hcomm, mul_assoc, hidem, ← mul_assoc,
        hp.isIdempotentElem.eq]
    · show star (p * E t) = p * E t
      rw [star_mul, (cfc_predicate (ind t) y : IsSelfAdjoint (E t)).star_eq,
        hp.isSelfAdjoint.star_eq, hcomm]
  have hsum : ∑ t ∈ hfin.toFinset, E t = 1 := by
    rw [← cfc_sum _ _ _ fun i _ => hcont _]
    rw [cfc_congr (g := 1) fun x hx => by
      simp [Finset.sum_apply, ind, hfin.mem_toFinset.2 hx]]
    exact cfc_one ℝ y hyh
  obtain ⟨t, -, hpt⟩ : ∃ t ∈ hfin.toFinset, p * E t = p := by
    by_contra hne
    push Not at hne
    apply hmin.1
    calc p = p * ∑ t ∈ hfin.toFinset, E t := by rw [hsum, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun t ht => ?_
        refine (hmin.2 _ (S.mul_mem hpS (cfc_mem hy hyh _)) (hproj t) ?_).resolve_right
          (hne t ht)
        rw [← mul_assoc, hp.isIdempotentElem.eq]
  have hyE : y * E t = (t : ℂ) • E t := by
    have h1 : y * E t = cfc (fun x => id x * ind t x) y := by
      rw [cfc_mul _ _ _ (hcont _) (hcont _), cfc_id ℝ y hyh]
    have h2 : (fun x => id x * ind t x) = fun x => t * ind t x := by
      funext x
      simp only [ind, id]
      split_ifs with h <;> simp [h]
    rw [h1, h2, cfc_const_mul _ _ _ (hcont _)]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) t (E t))
  refine ⟨t, ?_⟩
  calc y = y * (p * E t) := by rw [hpt, hyp]
    _ = p * (y * E t) := by rw [← mul_assoc, ← mul_assoc, hyp, hpy]
    _ = (t : ℂ) • p := by rw [hyE, mul_smul_comm, hpt]

theorem eq_smul_of_corner {S : Subalgebra ℂ (Matrix n n ℂ)} (hS : ∀ x ∈ S, xᴴ ∈ S)
    {p y : Matrix n n ℂ} (hpS : p ∈ S) (hp : IsStarProjection p) (hmin : IsMinimalIn S p)
    (hy : y ∈ S) (hpyp : p * y * p = y) : ∃ c : ℂ, y = c • p := by
  have hpp : p * p = p := hp.isIdempotentElem.eq
  have hph : pᴴ = p := hp.isSelfAdjoint.star_eq
  have hyh : p * yᴴ * p = yᴴ := by
    conv_rhs => rw [← hpyp]
    rw [conjTranspose_mul, conjTranspose_mul, hph, mul_assoc]
  have corner : ∀ z, p * z * p = z → p * z = z ∧ z * p = z := fun z hz =>
    ⟨by rw [← hz, ← mul_assoc, ← mul_assoc, hpp], by rw [← hz, mul_assoc, hpp]⟩
  let a := (1 / 2 : ℂ) • (y + yᴴ)
  let b := (Complex.I / 2) • (yᴴ - y)
  have ha : p * a * p = a := by
    simp only [a, mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul, hpyp, hyh]
  have hb : p * b * p = b := by
    simp only [b, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul, hpyp, hyh]
  have haS : a ∈ S := S.smul_mem (S.add_mem hy (hS y hy)) _
  have hbS : b ∈ S := S.smul_mem (S.sub_mem (hS y hy) hy) _
  have hah : IsSelfAdjoint a := by
    show aᴴ = a
    simp only [a, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
    congr 1
    simp
  have hbh : IsSelfAdjoint b := by
    show bᴴ = b
    simp only [b, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp only [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofNat]
    ring
  obtain ⟨c, hc⟩ := eq_smul_of_selfAdjoint hpS hp hmin haS hah (corner a ha).1 (corner a ha).2
  obtain ⟨d, hd⟩ := eq_smul_of_selfAdjoint hpS hp hmin hbS hbh (corner b hb).1 (corner b hb).2
  refine ⟨c + Complex.I * d, ?_⟩
  have hy' : y = a + Complex.I • b := by
    have : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      rw [mul_div_assoc', Complex.I_mul_I]
      ring
    simp only [a, b, smul_smul, this]
    module
  rw [hy', hc, hd, smul_smul, ← add_smul]

theorem isMinimalIn_one [Unique n] (S : Subalgebra ℂ (Matrix n n ℂ)) :
    IsMinimalIn S (1 : Matrix n n ℂ) := by
  refine ⟨one_ne_zero, fun e _ he _ => ?_⟩
  have h := congrFun (congrFun he.isIdempotentElem.eq default) default
  rw [Matrix.mul_apply, Fintype.sum_unique] at h
  have hext : ∀ c : ℂ, e default default = c → e = c • 1 := fun c hc => Matrix.ext fun i j => by
    rw [Subsingleton.elim i default, Subsingleton.elim j default, hc]
    simp
  rcases mul_eq_zero.1 (show e default default * (e default default - 1) = 0 by
    rw [mul_sub, h, mul_one, sub_self]) with h0 | h1
  · left
    rw [hext 0 h0, zero_smul]
  · right
    rw [hext 1 (sub_eq_zero.1 h1), one_smul]

omit [DecidableEq n] in
theorem trace_re_pos {p : Matrix n n ℂ} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    0 < (trace p).re := by
  have htr : trace p = trace (pᴴ * p) := by
    rw [show pᴴ = p from hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  have hpos : 0 < trace p := htr ▸ lt_of_le_of_ne
    (posSemidef_conjTranspose_mul_self p).trace_nonneg
    (Ne.symm (trace_conjTranspose_mul_self_eq_zero_iff.not.2 hp0))
  exact (Complex.pos_iff.1 hpos).1

def IsDecomposition (S : Subalgebra ℂ (Matrix n n ℂ)) (P : Finset (Matrix n n ℂ))
    (e : Matrix n n ℂ) : Prop :=
  (∀ a ∈ P, a ∈ S ∧ IsStarProjection a ∧ IsMinimalIn S a) ∧
    (∀ a ∈ P, ∀ b ∈ P, a ≠ b → a * b = 0) ∧ ∑ a ∈ P, a = e

theorem IsDecomposition.mul_self {S : Subalgebra ℂ (Matrix n n ℂ)} {P : Finset (Matrix n n ℂ)}
    {e : Matrix n n ℂ} (h : IsDecomposition S P e) {a : Matrix n n ℂ} (ha : a ∈ P) :
    a * e = a := by
  rw [← h.2.2, Finset.mul_sum, Finset.sum_eq_single a
    (fun b hb hba => h.2.1 a ha b hb (Ne.symm hba)) (fun h' => absurd ha h'),
    (h.1 a ha).2.1.isIdempotentElem.eq]

theorem IsDecomposition.self_mul {S : Subalgebra ℂ (Matrix n n ℂ)} {P : Finset (Matrix n n ℂ)}
    {e : Matrix n n ℂ} (h : IsDecomposition S P e) {a : Matrix n n ℂ} (ha : a ∈ P) :
    e * a = a := by
  rw [← h.2.2, Finset.sum_mul, Finset.sum_eq_single a
    (fun b hb hba => h.2.1 b hb a ha hba) (fun h' => absurd ha h'),
    (h.1 a ha).2.1.isIdempotentElem.eq]

theorem mul_eq_of_mul_eq {R : Type*} [Mul R] [StarMul R] {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hef : e * f = f) : f * e = f := by
  have := congrArg star hef
  rwa [star_mul, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq] at this

def cornerSub (S : Subalgebra ℂ (Matrix n n ℂ)) (e : Matrix n n ℂ) :
    Submodule ℂ (Matrix n n ℂ) where
  carrier := {y | y ∈ S ∧ e * y * e = y}
  zero_mem' := ⟨S.zero_mem, by simp⟩
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1, by rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨S.smul_mem hx.1 c, by rw [mul_smul_comm, smul_mul_assoc, hx.2]⟩

theorem finrank_cornerSub_lt {S : Subalgebra ℂ (Matrix n n ℂ)} {e x : Matrix n n ℂ} (heS : e ∈ S)
    (he : IsStarProjection e) (hx : IsStarProjection x) (hex : e * x = x) (hxe : x ≠ e) :
    Module.finrank ℂ (cornerSub S x) < Module.finrank ℂ (cornerSub S e) := by
  have hxe' := mul_eq_of_mul_eq he hx hex
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun y hy => ⟨hy.1, ?_⟩) fun h => hxe ?_
  · calc e * y * e = e * (x * y * x) * e := by rw [hy.2]
      _ = e * x * y * (x * e) := by simp only [mul_assoc]
      _ = y := by rw [hex, hxe', hy.2]
  · have hmem : e ∈ cornerSub S e := ⟨heS, by rw [he.isIdempotentElem.eq, he.isIdempotentElem.eq]⟩
    rw [← h] at hmem
    rw [← hmem.2, hxe', hx.isIdempotentElem.eq]

theorem exists_decomposition {S : Subalgebra ℂ (Matrix n n ℂ)} {e : Matrix n n ℂ} (heS : e ∈ S)
    (he : IsStarProjection e) : ∃ P, IsDecomposition S P e := by
  induction hk : Module.finrank ℂ (cornerSub S e) using Nat.strong_induction_on
    generalizing e with
  | _ k ih =>
  by_cases h0 : e = 0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  by_cases hmin : IsMinimalIn S e
  · exact ⟨{e}, by simpa using ⟨heS, he, hmin⟩, by simp, by simp⟩
  obtain ⟨f, hfS, hf, hef, hf0, hfe⟩ : ∃ f ∈ S, IsStarProjection f ∧ e * f = f ∧ f ≠ 0 ∧ f ≠ e := by
    by_contra hno
    push Not at hno
    exact hmin ⟨h0, fun f hfS hf hef => or_iff_not_imp_left.2 fun hf0 => hno f hfS hf hef hf0⟩
  have hfe' := mul_eq_of_mul_eq he hf hef
  let g := e - f
  have hg : IsStarProjection g := by
    refine ⟨?_, ?_⟩
    · show (e - f) * (e - f) = e - f
      rw [sub_mul, mul_sub, mul_sub, he.isIdempotentElem.eq, hef, hfe', hf.isIdempotentElem.eq]
      abel
    · show star (e - f) = e - f
      rw [star_sub, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
  have heg : e * g = g := by
    show e * (e - f) = e - f
    rw [mul_sub, he.isIdempotentElem.eq, hef]
  have hge : g ≠ e := fun h => hf0 (by simpa [g] using h)
  have hgS : g ∈ S := S.sub_mem heS hfS
  obtain ⟨P, hP⟩ := ih _ (hk ▸ finrank_cornerSub_lt heS he hf hef hfe) hfS hf rfl
  obtain ⟨Q, hQ⟩ := ih _ (hk ▸ finrank_cornerSub_lt heS he hg heg hge) hgS hg rfl
  have hfg : f * g = 0 := by
    show f * (e - f) = 0
    rw [mul_sub, hfe', hf.isIdempotentElem.eq, sub_self]
  have hgf : g * f = 0 := by
    show (e - f) * f = 0
    rw [sub_mul, hef, hf.isIdempotentElem.eq, sub_self]
  have hPQ : ∀ a ∈ P, ∀ b ∈ Q, a * b = 0 ∧ b * a = 0 := fun a ha b hb =>
    ⟨by rw [← hP.mul_self ha, ← hQ.self_mul hb, mul_assoc, ← mul_assoc f, hfg, zero_mul,
        mul_zero],
      by rw [← hQ.mul_self hb, ← hP.self_mul ha, mul_assoc, ← mul_assoc g, hgf, zero_mul,
        mul_zero]⟩
  have hdisj : Disjoint P Q := Finset.disjoint_left.2 fun a ha haQ =>
    (hP.1 a ha).2.2.1 (by rw [← (hP.1 a ha).2.1.isIdempotentElem.eq, (hPQ a ha a haQ).1])
  refine ⟨P ∪ Q, fun a ha => ?_, fun a ha b hb hab => ?_, ?_⟩
  · rcases Finset.mem_union.1 ha with ha | ha
    · exact hP.1 a ha
    · exact hQ.1 a ha
  · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
    · exact hP.2.1 a ha b hb hab
    · exact (hPQ a ha b hb).1
    · exact (hPQ b hb a ha).2
    · exact hQ.2.1 a ha b hb hab
  · rw [Finset.sum_union hdisj, hP.2.2, hQ.2.2]
    exact add_sub_cancel f e

end MaxQSub.General
