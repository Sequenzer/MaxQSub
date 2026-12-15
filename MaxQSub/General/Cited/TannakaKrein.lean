import MaxQSub.General.Cited.HaarState.Faithful
import Mathlib.Analysis.InnerProductSpace.Positive

namespace MaxQSub.General

open scoped ComplexOrder Matrix

variable {N : ℕ} {A : Type} [CStarAlgebra A]

theorem posSemidef_gram_of_nonneg {B : Type*} [CStarAlgebra B] {ω : B →ₗ[ℂ] ℂ}
    (hω : ∀ a, 0 ≤ ω (star a * a)) {ι : Type*} [Fintype ι] (X : ι → B) :
    (Matrix.of fun a b => ω (star (X a) * X b)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · ext a b
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, map_star_mul_comm hω, star_star]
  · have : star u ⬝ᵥ (Matrix.of (fun a b => ω (star (X a) * X b)) *ᵥ u) =
        ω (star (∑ a, u a • X a) * ∑ b, u b • X b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_sum, star_smul, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        Pi.star_apply, RCLike.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [this]
    exact hω _

theorem MagicUnitary.woronowicz_1988_banicaCollins_2007_tannakaKrein (M : MagicUnitary N A)
    (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (hfree : ∀ k z, M.IsFixed k z → ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I []) :
    M.IsFull := by
  classical
  obtain ⟨φ⟩ := M.woronowicz_1987_theorem_4_2_haarState hΔ hS
  intro f hf A' _ M'
  by_contra hx
  obtain ⟨ω, hω1, hωpos, hωx⟩ := exists_state_ne_zero hx
  apply hωx
  obtain ⟨s, c, hlen, rfl⟩ := exists_monomial_sum f
  have htransfer : ∀ P Q : Word N, ∑ K ∈ words N P.length, ω (M'.coeff P K) * φ.h (M.coeff K Q) =
      φ.h (M.coeff P Q) := by
    intro P Q
    obtain ⟨T, hT, hz⟩ := hfree P.length (fun K => φ.h (M.coeff K Q)) (φ.invariant P.length Q)
    have hnc : IsNoncrossing P.length fun K => φ.h (M.coeff K Q) := isNoncrossing_iff.2 ⟨T, hT, hz⟩
    have := congrArg ω (hnc.isFixed M' P rfl)
    simp only [map_sum, map_smul, smul_eq_mul, hω1, mul_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun K _ => mul_comm _ _
  let X : (Σ p : s, words N p.1.1.length) → A' := fun a => c a.1.1 • M'.coeff a.1.1.1 a.2.1
  let Y : (Σ p : s, words N p.1.1.length) → A := fun a => M.coeff a.2.1 a.1.1.2
  let e : (Σ p : s, words N p.1.1.length) → ℂ := fun a => if a.2.1 = a.1.1.2 then 1 else 0
  have hJ : ∀ p : s, p.1.2 ∈ words N p.1.1.length := fun p => mem_words.2 (hlen p.1 p.2).symm
  have hKlen : ∀ a : (Σ p : s, words N p.1.1.length), a.2.1.length = a.1.1.2.length :=
    fun a => (mem_words.1 a.2.2).trans (hlen a.1.1 a.1.2)
  have hxdec : M'.eval (∑ p ∈ s, c p • monomial p.1 p.2) = ∑ a, e a • X a := by
    simp only [map_sum, map_smul, M'.eval_monomial, Fintype.sum_sigma, X, e, ite_smul, one_smul,
      zero_smul]
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_coe_sort (words N p.1.1.length)
      (fun K => if K = p.1.2 then c p.1 • M'.coeff p.1.1 K else 0), Finset.sum_ite_eq',
      ite_eq_left_iff.2 fun h => absurd (hJ p) h]
  have hkey : ∑ a, ∑ b, ω (star (X a) * X b) * φ.h (star (Y a) * Y b) = 0 := by
    have hrhs : φ.h (star (M.eval (∑ p ∈ s, c p • monomial p.1 p.2)) *
        M.eval (∑ p ∈ s, c p • monomial p.1 p.2)) = ∑ p : s, ∑ q : s, star (c p) * c q *
          φ.h (M.coeff (p.1.1.reverse ++ q.1.1) (p.1.2.reverse ++ q.1.2)) := by
      rw [M.star_eval_mul_eval hlen, map_sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_sum, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun q _ => by rw [map_smul, smul_eq_mul]
    rw [hf, star_zero, zero_mul, map_zero] at hrhs
    rw [hrhs]
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← htransfer, List.length_append, List.length_reverse, sum_words_add,
      ← sum_words_reverse p.1.1.length, Finset.mul_sum, ← Finset.sum_coe_sort (words N p.1.1.length)]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (words N q.1.1.length)]
    refine Finset.sum_congr rfl fun L _ => ?_
    have hK : K.1.length = p.1.1.length := mem_words.1 K.2
    have hL : L.1.length = q.1.1.length := mem_words.1 L.2
    simp only [X, Y, star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
    rw [M'.star_coeff hK.symm, M'.coeff_append (by simp [hK]), M.star_coeff
      (hK.trans (hlen p.1 p.2)), M.coeff_append (by simp [hK, hlen p.1 p.2])]
    ring
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 (posSemidef_gram_of_nonneg hωpos X)
  have hentry : ∀ a b, ω (star (X a) * X b) = ∑ i, v i a * star (v i b) := fun a b => by
    have := congrFun (congrFun hv a) b
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  let G : Fin m → Poly N := fun i =>
    ∑ a, star (v i a) • monomial a.2.1 a.1.1.2
  have hG : ∀ i, M.eval (G i) = ∑ a, star (v i a) • Y a := fun i => by
    simp [G, map_sum, map_smul, M.eval_monomial, Y]
  have hterm : ∀ i, ∑ a, ∑ b, v i a * star (v i b) * φ.h (star (Y a) * Y b) =
      φ.h (star (M.eval (G i)) * M.eval (G i)) := fun i => by
    rw [hG]
    simp only [star_sum, star_smul, star_star, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_comm
  have hsum : ∑ i, φ.h (star (M.eval (G i)) * M.eval (G i)) = 0 := by
    rw [← hkey]
    simp only [← hterm, hentry, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  have hzero : ∀ i, ∑ a, star (v i a) * e a = 0 := fun i => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => φ.nonneg (G i)).1 hsum i
      (Finset.mem_univ i)
    have hev := hS (G i) (woronowicz_1987_haarState_faithful φ (G i) h0) 1
    simp only [G, map_sum, map_smul, smul_eq_mul, (perm 1).eval_monomial] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [perm_coeff 1 (hKlen a)]
    simp [e, eq_comm]
  have hfinal : ∀ i, ∑ b, e b * star (v i b) = 0 := fun i => by
    rw [← hzero i]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hexp : ω (star (∑ a, e a • X a) * ∑ a, e a • X a) =
      ∑ i, (∑ a, star (e a) * v i a) * ∑ b, e b * star (v i b) := by
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum,
      map_smul, smul_eq_mul, hentry]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hxdec, hexp]
  exact Finset.sum_eq_zero fun i _ => by rw [hfinal i, mul_zero]

end MaxQSub.General
