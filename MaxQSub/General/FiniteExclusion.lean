import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators

namespace MaxQSub.General

open Polynomial

theorem log_three_ge : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact (Real.exp_one_lt_d9.trans (by norm_num)).le

theorem log_three_halves_ge : 2 / 5 ≤ Real.log (3 / 2) := by
  have := Real.le_log_one_add_of_nonneg (x := 1 / 2) (by norm_num)
  norm_num at this ⊢
  exact this

theorem log_three_halves_le : Real.log (3 / 2) ≤ 5 / 12 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := Real.quadratic_le_exp_of_nonneg (x := 5 / 12) (by norm_num)
  exact le_trans (by norm_num) this

theorem log_le_tangent {t c : ℝ} (ht : 0 < t) (hc : 0 < c) : Real.log t ≤ Real.log c + t / c - 1 := by
  have := Real.log_le_sub_one_of_pos (div_pos ht hc)
  rw [Real.log_div ht.ne' hc.ne'] at this
  linarith

theorem auxiliary_bound {t : ℝ} (h0 : 0 < t) (h1 : t ≠ 1) :
    17 / 12 + 3 / 4 * Real.log t + 5 / 6 * Real.log |t - 1| ≤ t := by
  have h32 : Real.log (2 / 3) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  rcases h1.lt_or_gt with h | h
  · have a := log_le_tangent h0 (c := 1 / 3) (by norm_num)
    have b := log_le_tangent (t := 1 - t) (by linarith) (c := 2 / 3) (by norm_num)
    have c : Real.log (1 / 3) = -Real.log 3 := by rw [← Real.log_inv]; norm_num
    rw [abs_sub_comm, abs_of_pos (by linarith : 0 < 1 - t)]
    linarith [log_three_ge, log_three_halves_ge]
  · have a := log_le_tangent h0 (c := 9 / 4) (by norm_num)
    have b := log_le_tangent (t := t - 1) (by linarith) (c := 5 / 4) (by norm_num)
    have c : Real.log (9 / 4) = 2 * Real.log (3 / 2) := by rw [← Real.log_rpow (by norm_num)]; norm_num
    have d := Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num)
    rw [abs_of_pos (by linarith : 0 < t - 1)]
    linarith [log_three_halves_le]

theorem one_le_abs_eval {Q : ℤ[X]} {t : Multiset ℝ}
    (hQ : Q.map (Int.castRingHom ℝ) = (t.map fun a => X - C a).prod) (n : ℤ)
    (hn : ∀ a ∈ t, a ≠ n) : 0 ≤ (t.map fun a : ℝ => Real.log |a - n|).sum := by
  have hval : ((Q.eval n : ℤ) : ℝ) = (t.map fun a : ℝ => (n : ℝ) - a).prod := by
    have := congrArg (eval (n : ℝ)) hQ
    simpa [eval_multiset_prod, eval_intCast_map] using this
  have hne : (t.map fun a : ℝ => (n : ℝ) - a).prod ≠ 0 := by
    simpa [Multiset.prod_eq_zero_iff, sub_eq_zero, eq_comm] using fun h => hn _ h rfl
  have hone : 1 ≤ |(t.map fun a : ℝ => (n : ℝ) - a).prod| := by
    rw [← hval] at hne ⊢
    exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
  have hlog : Real.log |(t.map fun a : ℝ => (n : ℝ) - a).prod| =
      (t.map fun a : ℝ => Real.log |a - n|).sum := by
    clear hval hone hQ
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at hne ⊢
      rw [abs_mul, Real.log_mul (by simpa using left_ne_zero_of_mul hne)
        (by simpa using right_ne_zero_of_mul hne), abs_sub_comm,
        ih (fun b hb => hn b (Multiset.mem_cons_of_mem hb)) (right_ne_zero_of_mul hne)]
  rw [← hlog]
  exact Real.log_nonneg hone

theorem no_integral_spectrum {P : ℤ[X]} {s : Multiset ℝ}
    (hP : P.map (Int.castRingHom ℝ) = (s.map fun a => X - C a).prod) (hs : ∀ a ∈ s, 0 ≤ a)
    (hcard : 0 < s.card) (h1 : s.sum = s.card) (h2 : (s.map fun a : ℝ => a ^ 2).sum = 2 * (s.card : ℝ))
    (h3 : (s.map fun a : ℝ => a ^ 3).sum = 5 * (s.card : ℝ)) (h4 : (s.map fun a : ℝ => a ^ 4).sum = 14 * (s.card : ℝ))
    (h5 : (s.map fun a : ℝ => a ^ 5).sum = 42 * (s.card : ℝ)) (h6 : (s.map fun a : ℝ => a ^ 6).sum = 132 * (s.card : ℝ)) :
    False := by
  classical
  set n₀ := s.count 0
  set n₁ := s.count 1
  set t := s.filter fun a => a ≠ 0 ∧ a ≠ 1
  have hsplit : s = Multiset.replicate n₀ 0 + Multiset.replicate n₁ 1 + t := by
    ext a
    simp only [Multiset.count_add, Multiset.count_replicate, t, Multiset.count_filter]
    rcases eq_or_ne a 0 with rfl | h0
    · simp [n₀]
    · rcases eq_or_ne a 1 with rfl | h1'
      · simp [n₁]
      · simp [h0, h1', h0.symm, h1'.symm]
  have hmonic : (X ^ n₀ * (X - 1) ^ n₁ : ℤ[X]).Monic :=
    (monic_X_pow _).mul ((monic_X_sub_C (1 : ℤ)).pow n₁)
  have hQ : (P /ₘ (X ^ n₀ * (X - 1) ^ n₁)).map (Int.castRingHom ℝ) =
      (t.map fun a => X - C a).prod := by
    rw [map_divByMonic _ hmonic, hP, hsplit]
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
      Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub, Polynomial.map_one,
      map_zero, sub_zero, map_one]
    exact mul_divByMonic_cancel_left _ ((monic_X_pow _).mul ((monic_X_sub_C (1 : ℝ)).pow n₁))
  have ht : ∀ a ∈ t, 0 < a ∧ a ≠ 1 := fun a ha => by
    obtain ⟨h, h0, h1⟩ := by simpa [t] using ha
    exact ⟨(hs a h).lt_of_ne' h0, h1⟩
  have hlog0 := one_le_abs_eval hQ 0 fun a ha => by simpa using (ht a ha).1.ne'
  have hlog1 := one_le_abs_eval hQ 1 fun a ha => by simpa using (ht a ha).2
  have hmass : 17 / 12 * (t.card : ℝ) ≤ t.sum := by
    have key : ∀ r : Multiset ℝ, (∀ a ∈ r, 0 < a ∧ a ≠ 1) → 17 / 12 * (r.card : ℝ) +
        3 / 4 * (r.map fun a : ℝ => Real.log |a - (0 : ℤ)|).sum +
        5 / 6 * (r.map fun a : ℝ => Real.log |a - (1 : ℤ)|).sum ≤ r.sum := by
      intro r
      induction r using Multiset.induction with
      | empty => simp
      | cons a r ih =>
        intro hr
        have := auxiliary_bound (hr a (by simp)).1 (hr a (by simp)).2
        have := ih fun b hb => hr b (Multiset.mem_cons_of_mem hb)
        have habs := abs_of_pos (hr a (by simp)).1
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one, Int.cast_zero, sub_zero, Int.cast_one, habs] at *
        linarith
    have := key t ht
    push_cast at this hlog0 hlog1
    linarith
  have hD : (s.card : ℝ) = n₀ + n₁ + t.card := by
    conv_lhs => rw [hsplit]
    simp
  have hsum : s.sum = n₁ + t.sum := by
    conv_lhs => rw [hsplit]
    simp
  have hsquare : (s.map fun a : ℝ => (9 - 29 * a + 18 * a ^ 2 - 3 * a ^ 3) ^ 2).sum = 23 * (s.card : ℝ) := by
    have expand : ∀ r : Multiset ℝ, (r.map fun a : ℝ => (9 - 29 * a + 18 * a ^ 2 - 3 * a ^ 3) ^ 2).sum =
        81 * r.card - 522 * r.sum + 1165 * (r.map fun a : ℝ => a ^ 2).sum - 1098 * (r.map fun a : ℝ => a ^ 3).sum +
        498 * (r.map fun a : ℝ => a ^ 4).sum - 108 * (r.map fun a : ℝ => a ^ 5).sum + 9 * (r.map fun a : ℝ => a ^ 6).sum := by
      intro r
      induction r using Multiset.induction with
      | empty => simp
      | cons a r ih => simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          Nat.cast_add, Nat.cast_one, ih]; ring
    rw [expand, h1, h2, h3, h4, h5, h6]
    ring
  have hlower : 81 * (n₀ : ℝ) + 25 * n₁ ≤
      (s.map fun a : ℝ => (9 - 29 * a + 18 * a ^ 2 - 3 * a ^ 3) ^ 2).sum := by
    rw [hsplit]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul]
    have : 0 ≤ (t.map fun a : ℝ => (9 - 29 * a + 18 * a ^ 2 - 3 * a ^ 3) ^ 2).sum :=
      Multiset.sum_nonneg (by simp only [Multiset.mem_map]; rintro _ ⟨a, -, rfl⟩; positivity)
    linarith
  have : (0 : ℝ) < s.card := by exact_mod_cast hcard
  have hn₁ : (0 : ℝ) ≤ n₁ := by positivity
  linarith

end MaxQSub.General
