import MaxQSub.General.Six
import MaxQSub.General.Sharp

namespace MaxQSub.General

theorem not_oddComparison_seven_four : ¬ OddComparison 7 5 (exactBound 7 5) 4 := by
  rw [OddComparison, not_le]
  norm_num [exactBound, heightRatio, lowerBound, dimensionRatio, dimension, endedDimension,
    doubledFactor, sharedFactor, Nat.even_iff]

theorem not_oddComparison_seven_five : ¬ OddComparison 7 5 (exactBound 7 5) 5 := by
  rw [OddComparison, not_le]
  norm_num [exactBound, heightRatio, lowerBound, dimensionRatio, dimension, endedDimension,
    doubledFactor, sharedFactor, Nat.even_iff]

theorem not_evenComparison_seven_five : ¬ EvenComparison 7 5 (exactBound 7 5) 5 := by
  have hop := operatorBound_sq_le (N := 7) (m := 5) (by norm_num [sharedFactor, sharedLength,
    evenMass, dimension, endedDimension, Nat.even_iff]) (by norm_num [dimension])
  rw [EvenComparison, not_le]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop ?_) _) ?_
  · norm_num [exactBound, heightRatio, doubledFactor, dimension, endedDimension, Nat.even_iff]
  norm_num [exactBound, heightRatio, lowerBound, endedRatio, dimensionRatio, dimension,
    endedDimension, doubledFactor, sharedFactor, sharedLength, evenMass, Nat.even_iff]

theorem refined_seven_bound :
    exactBound (7 : ℝ) 5 3 / dimension 7 3 ≤ lowerBound 7 5 (exactBound 7 5) 3 / dimension 7 2 ∧
      (lowerBound 7 5 (exactBound 7 5) 3 / dimension 7 2 - exactBound (7 : ℝ) 5 3 / dimension 7 3) *
          (9190 / 609) + exactBound (7 : ℝ) 5 3 / dimension 7 3 *
            (exactBound 7 5 5 + lowerBound 7 5 (exactBound 7 5) 5) <
        (dimensionRatio 7 5 3 - dimensionRatio 7 5 (3 + 1)) ^ 2 /
          (1 / dimension 7 3 - 1 / dimension 7 (3 + 1)) * (if Even 3 then 1 else 5 ^ 2 / 7) := by
  norm_num [exactBound, heightRatio, lowerBound, dimensionRatio, dimension, endedDimension,
    doubledFactor, sharedFactor, Nat.even_iff]

theorem isSpread_seven : IsSpread (dimension (7 : ℝ)) (endedDimension 7) (47 / 10) (19 / 20) := by
  have hd := growth_of_recursion (a := dimension (7 : ℝ)) (t := 5) (r := 47 / 10) (by norm_num)
    (by norm_num) (fun i => by rw [dimension_succ_succ]; norm_num) (by norm_num [dimension])
    (by norm_num [dimension])
  have hl := growth_of_recursion (a := endedDimension (7 : ℝ)) (t := 5) (r := 47 / 10)
    (by norm_num) (by norm_num) (fun i => by rw [endedDimension_succ_succ]; norm_num)
    (by norm_num [endedDimension]) (by norm_num [endedDimension])
  have hle : ∀ i, endedDimension (7 : ℝ) i ≤ dimension 7 i := fun i => by
    cases i with
    | zero => norm_num [dimension, endedDimension]
    | succ i => linarith [dimension_eq_add (7 : ℝ) i, (hl i).1]
  refine ⟨by norm_num, by norm_num, fun i => (hd i).1, fun i => (hl i).1, fun i => (hd i).2,
    fun i => (hl i).2, hle, fun i => ?_, fun a b => ?_, fun a b => ?_⟩
  · cases i with
    | zero => norm_num [dimension, endedDimension]
    | succ i =>
      rw [dimension_eq_add]
      linarith [(hl i).2]
  · rcases a with _ | a
    · simp only [dimension, zero_add, one_mul]
      linarith [hle b, (hl b).1]
    rcases b with _ | b
    · simp only [endedDimension, add_zero, mul_one]
      linarith [(hd (a + 1)).1]
    have := mul_le_of_growth (by norm_num) (hd a).1 (hl b).1 (hd a).2 (hl b).2
      (dimension_add 7 a b)
    linarith [mul_pos (hd (a + 1)).1 (hl (b + 1)).1]
  · rcases a with _ | a
    · simp only [endedDimension, zero_add, one_mul]
      linarith [(hl b).1]
    rcases b with _ | b
    · simp only [endedDimension, add_zero, mul_one]
      linarith [(hl (a + 1)).1]
    have := mul_le_of_growth (by norm_num) (hl a).1 (hl b).1 (hl a).2 (hl b).2
      (endedDimension_add 7 a b)
    linarith [mul_pos (hl (a + 1)).1 (hl (b + 1)).1]

theorem upperBound_seven_even (i : ℕ) :
    upperBound (7 : ℝ) 5 (2 * (i + 1)) = dimension 7 i * (4 / 3) := by
  rw [upperBound, ite_eq_left (by simp), show 2 * (i + 1) / 2 - 1 = i by omega]
  norm_num

theorem upperBound_seven_odd (i : ℕ) :
    upperBound (7 : ℝ) 5 (2 * i + 1) = 10 / 7 * endedDimension 7 i := by
  rw [upperBound, ite_eq_right (by simp), show (2 * i + 1) / 2 = i by omega]
  norm_num

theorem doubledFactor_seven_ge (i : ℕ) : 653 / 1000 ≤ doubledFactor (7 : ℝ) (i + 1) := by
  have h := isSpread_seven.l_pos i
  have : 2 * dimension (7 : ℝ) i / (7 * endedDimension 7 i) ≤ 347 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [isSpread_seven.d_le_l i]
  rw [doubledFactor, Nat.add_sub_cancel]
  linarith

theorem sharedFactor_seven_bounds (i : ℕ) :
    227 / 50 ≤ sharedFactor (7 : ℝ) (i + 1) ∧ sharedFactor (7 : ℝ) (i + 1) ≤ 7 := by
  have h := isSpread_seven.l_pos i
  have h' := isSpread_seven.d_pos (i + 1)
  have : 2 * 7 * endedDimension (7 : ℝ) i / dimension 7 (i + 1) ≤ 123 / 50 := by
    rw [div_le_div_iff₀ h' (by norm_num), dimension_eq_add]
    linarith [isSpread_seven.l_growth i]
  rw [sharedFactor, Nat.add_sub_cancel]
  have h0 : 0 < 2 * 7 * endedDimension (7 : ℝ) i / dimension 7 (i + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem lowerBound_seven_even_le (i : ℕ) :
    lowerBound (7 : ℝ) 5 (upperBound 7 5) (2 * (i + 1)) ≤ 10 / 7 / (653 / 1000) * endedDimension (7 : ℝ) i := by
  have h := isSpread_seven.l_pos i
  rw [lowerBound, ite_eq_left (by simp), show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
    show 2 * (i + 1) / 2 = i + 1 by omega, upperBound_seven_odd]
  calc _ ≤ 10 / 7 * endedDimension (7 : ℝ) i / (653 / 1000) := by
        gcongr
        exact doubledFactor_seven_ge i
    _ = _ := by ring

theorem lowerBound_seven_odd_le (i : ℕ) :
    lowerBound (7 : ℝ) 5 (upperBound 7 5) (2 * (i + 1) + 1) ≤ 100 / 3 / (227 / 50) * dimension (7 : ℝ) i := by
  have h := isSpread_seven.d_pos i
  rw [lowerBound, ite_eq_right (by simp), show 2 * (i + 1) + 1 - 1 = 2 * (i + 1) by omega,
    show (2 * (i + 1) + 1) / 2 = i + 1 by omega, upperBound_seven_even]
  calc _ ≤ 5 ^ 2 * (dimension (7 : ℝ) i * (4 / 3)) / (227 / 50) := by
        gcongr
        exact (sharedFactor_seven_bounds i).1
    _ = _ := by ring

theorem odd_gap_seven_ge {j : ℕ} (hj : 6 ≤ j) :
    (2 / 5) ^ 2 * 25 ≤ (dimensionRatio (7 : ℝ) 5 (j + 1) - dimensionRatio (7 : ℝ) 5 (j + 1 + 1)) ^ 2 /
      (1 / dimension (7 : ℝ) (j + 1) - 1 / dimension (7 : ℝ) (j + 1 + 1)) := by
  have hd := isSpread_seven.d_pos
  have he := fun i => dimension_pos (y := (5 : ℝ)) (by norm_num) i
  have hdrop := drop_of_le (t := 5) (t' := 3) (n := 1) (by norm_num)
    (fun i => by rw [dimension_succ_succ]; norm_num) (fun i => by rw [dimension_succ_succ]; norm_num)
    he hd (by norm_num [dimension]) (show 1 ≤ j + 1 by omega)
  refine le_trans ?_ (gap_ge_of_fall (θ := 2 / 5) (by norm_num) (he _) (hd _)
    (dimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 13 / 5) (t := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => by
      have := (growth_of_recursion (a := dimension (5 : ℝ)) (t := 3) (r := 13 / 5) (by norm_num)
        (by norm_num) (fun i => by rw [dimension_succ_succ]; norm_num) (by norm_num [dimension])
        (by norm_num [dimension]) i).2
      exact this)
    (fun i => by linarith [dimension_succ_le (y := 7) (by norm_num) i]) ?_ hj
  norm_num [dimension]

theorem even_gap_seven_ge {j : ℕ} (hj : 7 ≤ j) :
    (2 / 5) ^ 2 * 22 ≤ (endedRatio (7 : ℝ) 5 (j + 1) - endedRatio (7 : ℝ) 5 (j + 1 + 1)) ^ 2 /
      (1 / endedDimension (7 : ℝ) (j + 1) - 1 / endedDimension (7 : ℝ) (j + 1 + 1)) := by
  have hd := isSpread_seven.l_pos
  have he := fun i => endedDimension_pos (y := (5 : ℝ)) (by norm_num) i
  have hdrop := drop_of_le (t := 5) (t' := 3) (n := 0) (by norm_num)
    (fun i => by rw [endedDimension_succ_succ]; norm_num)
    (fun i => by rw [endedDimension_succ_succ]; norm_num) he hd
    (by norm_num [endedDimension]) (Nat.zero_le (j + 1))
  refine le_trans ?_ (gap_ge_of_fall (θ := 2 / 5) (by norm_num) (he _) (hd _)
    (endedDimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 13 / 5) (t := 5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => (growth_of_recursion (a := endedDimension (5 : ℝ)) (t := 3)
      (r := 13 / 5) (by norm_num) (by norm_num) (fun i => by rw [endedDimension_succ_succ]; norm_num)
      (by norm_num [endedDimension]) (by norm_num [endedDimension]) i).2)
    (fun i => by linarith [endedDimension_succ_le (y := 7) (by norm_num) (i + 1)]) ?_ hj
  norm_num [endedDimension]

theorem not_oddComparison_seven_even {i : ℕ} (hi : 2 ≤ i) :
    ¬ OddComparison 7 5 (upperBound 7 5) (2 * (i + 2)) := by
  rw [OddComparison, ite_eq_left (by simp), mul_one, not_le]
  refine (lt_of_le_of_lt ?_ (by norm_num : 10 / 7 / (653 / 1000) * (4 / 3) / (19 / 20) *
    (1 + 1 / (47 / 10)) < ((2 : ℝ) / 5) ^ 2 * 25)).trans_le
      (odd_gap_seven_ge (show 6 ≤ 2 * i + 3 by omega))
  rw [show upperBound (7 : ℝ) 5 (2 * (i + 2) + 2) = _ from upperBound_seven_even (i + 2),
    show upperBound (7 : ℝ) 5 (2 * (i + 2)) = _ from upperBound_seven_even (i + 1)]
  exact isSpread_seven.odd_even_bound (by norm_num) (by norm_num) i (lowerBound_seven_even_le (i + 1))
    (lowerBound_seven_even_le (i + 2))

theorem not_oddComparison_seven_odd {i : ℕ} (hi : 1 ≤ i) :
    ¬ OddComparison 7 5 (upperBound 7 5) (2 * (i + 2) + 1) := by
  rw [OddComparison, ite_eq_right (by simp), not_le]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (by norm_num : 100 / 3 / (227 / 50) * (10 / 7) /
    (19 / 20) * (1 + 1 / (47 / 10)) < ((2 : ℝ) / 5) ^ 2 * 25 * (5 ^ 2 / 7)))
    (mul_le_mul_of_nonneg_right (odd_gap_seven_ge (show 6 ≤ 2 * i + 4 by omega)) (by norm_num))
  rw [show 2 * (i + 2) + 1 + 2 = 2 * (i + 3) + 1 by ring, upperBound_seven_odd, upperBound_seven_odd]
  exact isSpread_seven.odd_odd_bound (by norm_num) (by norm_num) i (lowerBound_seven_odd_le (i + 1))
    (lowerBound_seven_odd_le (i + 2))

theorem not_evenComparison_seven_even {i : ℕ} (hi : 2 ≤ i) :
    ¬ EvenComparison 7 5 (upperBound 7 5) (2 * (i + 3)) := by
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 7) (by norm_num) (2 * i + 5)
  have hE := isSpread_seven.l_pos (2 * i + 5)
  have hshared := (sharedFactor_seven_bounds (i + 1)).1
  have hlen : sharedLength (2 * (i + 3)) = i + 2 := by
    rw [sharedLength, ite_eq_left (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 7) (m := 2 * (i + 3))
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 227 / 50).trans_le hshared) hC).le)
    (isSpread_seven.d_pos _)
  rw [hlen] at hop
  have hφ : 1 - dimensionRatio (7 : ℝ) 5 1 ^ 2 = 5 / 9 := by
    norm_num [dimensionRatio, dimension]
  rw [EvenComparison, ite_eq_left (by simp), ite_eq_left (by simp), not_le,
    show 2 * (i + 3) = 2 * i + 5 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (by norm_num : (5 : ℝ) ^ 2 * (4 / 3) ^ 2 *
      ((1 + 1 / (47 / 10)) ^ 2 / (7 * (19 / 20 * (47 / 10))) +
        2 * (1 + 1 / (47 / 10)) / (227 / 50 * (19 / 20 * (47 / 10) ^ 2))) +
      10 / 7 * (5 / 9) * 5 / (19 / 20) < (2 / 5) ^ 2 * 22 * (5 ^ 2 / 7)))
    (mul_le_mul_of_nonneg_right (even_gap_seven_ge (show 7 ≤ 2 * i + 4 by omega)) (by norm_num))
  rw [show upperBound (7 : ℝ) 5 (2 * i + 5 + 1) = _ from upperBound_seven_even (i + 2),
    show upperBound (7 : ℝ) 5 (2 * i + 5) = _ from upperBound_seven_odd (i + 2), hφ,
    show (2 * i + 5 + 1) / 2 - 1 = i + 2 by omega, show (2 * i + 5 + 1) / 2 + 1 = i + 4 by omega]
  refine isSpread_seven.even_even_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hshared i ?_ hop (by linarith [dimension_succ_le (y := 7) (by norm_num) (i + 2)])
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hE] at hC'
  linarith [show 7 * evenMass 7 (2 * (i + 3)) * endedDimension 7 (2 * i + 5) ≤ (1 : ℝ) from hC']

theorem not_evenComparison_seven_odd {i : ℕ} (hi : 2 ≤ i) :
    ¬ EvenComparison 7 5 (upperBound 7 5) (2 * (i + 2) + 1) := by
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 7) (by norm_num) (2 * i + 4)
  have hshared := sharedFactor_seven_bounds (i + 2)
  have hlen : sharedLength (2 * (i + 2) + 1) = i + 3 := by
    rw [sharedLength, ite_eq_right (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 7) (m := 2 * (i + 2) + 1)
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 227 / 50).trans_le hshared.1) hC).le)
    (isSpread_seven.d_pos _)
  rw [hlen] at hop
  rw [EvenComparison, ite_eq_right (by simp), ite_eq_right (by simp), not_le,
    show 2 * (i + 2) + 1 = 2 * i + 4 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (by norm_num : ((10 : ℝ) / 7) ^ 2 / (653 / 1000) *
      ((1 + 2 / (47 / 10)) / (19 / 20)) + 4 / 3 * (10 / 7 + 100 / 3 / (227 / 50) *
        ((1 + 1 / (47 / 10)) / (47 / 10))) / (19 / 20) < (2 / 5) ^ 2 * 22 * (5 ^ 2 / 7)))
    (mul_le_mul_of_nonneg_right (even_gap_seven_ge (show 7 ≤ 2 * i + 3 by omega)) (by norm_num))
  rw [show upperBound (7 : ℝ) 5 (2 * i + 4 + 1 + 2) = _ from upperBound_seven_odd (i + 3),
    show upperBound (7 : ℝ) 5 (2 * i + 4 + 1) = _ from upperBound_seven_odd (i + 2),
    show upperBound (7 : ℝ) 5 (2 * i + 4) = _ from upperBound_seven_even (i + 1),
    show (2 * i + 4) / 2 = i + 2 by omega]
  exact isSpread_seven.even_odd_bound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (doubledFactor_seven_ge (i + 1)) i
    (hop.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hshared.2 hC.le).trans hC') _))
    (lowerBound_seven_odd_le (i + 2))

theorem not_oddComparison_seven_six : ¬ OddComparison 7 5 (upperBound 7 5) 6 := by
  rw [OddComparison, not_le]
  norm_num [upperBound, lowerBound, dimensionRatio, dimension, endedDimension, doubledFactor,
    sharedFactor, Nat.even_iff]

theorem not_evenComparison_seven_plain {m : ℕ} (hm : m = 6 ∨ m = 7 ∨ m = 8) :
    ¬ EvenComparison 7 5 (upperBound 7 5) m := by
  have hop := operatorBound_sq_le (N := 7) (m := m) (by
    rcases hm with rfl | rfl | rfl <;>
      norm_num [sharedFactor, sharedLength, evenMass, dimension, endedDimension, Nat.even_iff])
    (dimension_pos (by norm_num) m)
  rw [EvenComparison, not_le]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop ?_) _) ?_
  · rcases hm with rfl | rfl | rfl <;>
      norm_num [upperBound, sharedFactor, doubledFactor, dimension, endedDimension, Nat.even_iff]
  rcases hm with rfl | rfl | rfl <;>
    norm_num [upperBound, lowerBound, endedRatio, dimensionRatio, dimension, endedDimension,
      doubledFactor, sharedFactor, sharedLength, evenMass, Nat.even_iff]

theorem not_comparison_seven_exact {k : ℕ} (hk : 9 ≤ k) (hk' : k ≤ 11) :
    ¬ Comparison 7 5 (exactBound 7 5) k := by
  obtain rfl | rfl | rfl : k = 9 ∨ k = 10 ∨ k = 11 := by omega
  · simpa [Comparison, Nat.even_iff] using not_oddComparison_seven_four
  · simpa [Comparison, Nat.even_iff] using not_evenComparison_seven_five
  · simpa [Comparison, Nat.even_iff] using not_oddComparison_seven_five

theorem not_comparison_seven {k : ℕ} (hk : 12 ≤ k) : ¬ Comparison 7 5 (upperBound 7 5) k := by
  rw [Comparison]
  split_ifs with hkeven
  · obtain ⟨m, rfl⟩ := hkeven.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos]
    obtain h | hm : (m = 6 ∨ m = 7 ∨ m = 8) ∨ 9 ≤ m := by omega
    · exact not_evenComparison_seven_plain h
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
      exact not_evenComparison_seven_even (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_evenComparison_seven_odd (by omega)
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hkeven
    rw [show (2 * m + 1) / 2 = m by omega]
    obtain rfl | hm : m = 6 ∨ 7 ≤ m := by omega
    · exact not_oddComparison_seven_six
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_seven_even (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_seven_odd (by omega)

theorem split_interval_bound {c ε s t γ g a a' U b b' D l r cb tb : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hst : s ^ 2 + t ^ 2 = 1) (hl0 : 0 ≤ l) (hl : l ≤ s) (hr : s ≤ r) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ g) (ha0 : 0 ≤ a) (ha : a ≤ a') (hU : 0 ≤ U) (hb0 : 0 ≤ b) (hb : b ≤ b')
    (hq : (c - ε) ^ 2 ≤ D + c * s * γ) (hcb : D + cb * (g * r) ≤ (cb - ε) ^ 2)
    (hcb' : g * r ≤ 2 * (cb - ε)) (htb0 : 0 ≤ tb) (htb : 1 - l ^ 2 ≤ tb ^ 2) :
    c * s * a * U + t * b ≤ cb * r * a' * U + tb * b' := by
  have hβ : c * s * γ ≤ c * (g * r) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hr hγ hγ0 (hs.trans hr) |>.trans_eq (mul_comm _ _)) hc
  have hcc : c ≤ cb := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlt)]
  have htt : t ≤ tb := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul hl hl hl0 hs, mul_lt_mul'' hlt hlt htb0 htb0]
  have hcb0 : 0 ≤ cb := hc.trans hcc
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hcc hr hs hcb0) ha ha0
    (mul_nonneg hcb0 (hs.trans hr))) hU) (mul_le_mul htt hb hb0 htb0)

theorem exists_interval (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ i < n, (i : ℝ) / n ≤ s ∧ s ≤ (i + 1) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h : s * n < n
  · refine ⟨⌊s * n⌋₊, (Nat.floor_lt (by positivity)).2 h, ?_, ?_⟩
    · rw [div_le_iff₀ hn']
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hn']
      exact (Nat.lt_floor_add_one _).le
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · rw [Nat.cast_pred hn, div_le_iff₀ hn']
      nlinarith
    · rw [Nat.cast_pred hn, sub_add_cancel, div_self hn'.ne']
      exact hs1

theorem not_splitComparison_seven : ¬ SplitComparison 7 5 (exactBound 7 5) 4 := by
  rintro ⟨c, hc, h⟩
  obtain ⟨s, t, hs, ht, hst, hq, hv⟩ := h (1 / 10 ^ 6) (by norm_num) (by norm_num [dimension])
  simp only [show (4 : ℕ) / 2 - 1 = 1 by norm_num, show (4 : ℕ) - 1 = 3 by norm_num,
    show (4 : ℕ) + 2 = 6 by norm_num] at hq hv
  have hd : dimension (7 : ℝ) 4 = 666 := by norm_num [dimension]
  have hvalue : (5 : ℝ) * (endedRatio 7 5 3 - endedRatio 7 5 4) / 7 = 5246 / 88711 := by
    norm_num [endedRatio, endedDimension]
  have hU4 : exactBound (7 : ℝ) 5 4 = 560680 / 92713 := by
    norm_num [exactBound, heightRatio, dimension, endedDimension, Nat.even_iff]
  rw [hd] at hq
  rw [hvalue, hU4] at hv
  have hU : (0 : ℝ) ≤ 560680 / 92713 := by norm_num
  have hγ0 := Real.sqrt_nonneg (sharedFactor (7 : ℝ) 1 * evenMass 7 4)
  have hγ : √(sharedFactor (7 : ℝ) 1 * evenMass 7 4) ≤ 84661 / 1250000 :=
    (Real.sqrt_le_sqrt (by norm_num [sharedFactor, evenMass, dimension, endedDimension])).trans_eq
      (Real.sqrt_sq (by norm_num))
  have ha0 := Real.sqrt_nonneg ((5 : ℝ) ^ 2 / sharedFactor 7 1 * evenMass 7 4)
  have ha : √((5 : ℝ) ^ 2 / sharedFactor 7 1 * evenMass 7 4) ≤ 145133 / 2000000 :=
    (Real.sqrt_le_sqrt (by norm_num [sharedFactor, evenMass, dimension, endedDimension])).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hb0 := Real.sqrt_nonneg (evenMass (7 : ℝ) 4 * (exactBound 7 5 3 *
    (exactBound 7 5 6 + lowerBound 7 5 (exactBound 7 5) 6) / dimension 7 3))
  have hb : √(evenMass (7 : ℝ) 4 * (exactBound 7 5 3 *
      (exactBound 7 5 6 + lowerBound 7 5 (exactBound 7 5) 6) / dimension 7 3)) ≤
        499877 / 10000000 :=
    (Real.sqrt_le_sqrt (by norm_num [evenMass, exactBound, heightRatio, lowerBound,
      doubledFactor, dimension, endedDimension, Nat.even_iff])).trans_eq
      (Real.sqrt_sq (by norm_num))
  obtain ⟨i, hi, hl, hr⟩ := exists_interval 30 (by norm_num) hs (by nlinarith)
  interval_cases i
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 0/1) (r := 1/30)
      (cb := 99739/2500000) (tb := 1/1) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/30) (r := 1/15)
      (cb := 205369/5000000) (tb := 19989/20000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/15) (r := 1/10)
      (cb := 211423/5000000) (tb := 49889/50000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/10) (r := 2/15)
      (cb := 435279/10000000) (tb := 99499/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 2/15) (r := 1/6)
      (cb := 89607/2000000) (tb := 24777/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/6) (r := 1/5)
      (cb := 461109/10000000) (tb := 49301/50000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/5) (r := 7/30)
      (cb := 474497/10000000) (tb := 4899/5000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 7/30) (r := 4/15)
      (cb := 97639/2000000) (tb := 2431/2500) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 4/15) (r := 3/10)
      (cb := 125549/2500000) (tb := 96379/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 3/10) (r := 1/3)
      (cb := 103299/2000000) (tb := 47697/50000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/3) (r := 11/30)
      (cb := 106217/2000000) (tb := 94281/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 11/30) (r := 2/5)
      (cb := 545959/10000000) (tb := 23259/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 2/5) (r := 13/30)
      (cb := 561109/10000000) (tb := 22913/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 13/30) (r := 7/15)
      (cb := 36033/625000) (tb := 22531/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 7/15) (r := 1/2)
      (cb := 592209/10000000) (tb := 22111/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 1/2) (r := 8/15)
      (cb := 304071/5000000) (tb := 86603/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 8/15) (r := 17/30)
      (cb := 1951/31250) (tb := 84591/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 17/30) (r := 3/5)
      (cb := 128147/2000000) (tb := 16479/20000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 3/5) (r := 19/30)
      (cb := 657379/10000000) (tb := 4/5) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 19/30) (r := 2/3)
      (cb := 337121/5000000) (tb := 19347/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 2/3) (r := 7/10)
      (cb := 345659/5000000) (tb := 9317/12500) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 7/10) (r := 11/15)
      (cb := 708597/10000000) (tb := 14283/20000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 11/15) (r := 23/30)
      (cb := 363037/5000000) (tb := 67987/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 23/30) (r := 4/5)
      (cb := 371869/5000000) (tb := 12841/20000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 4/5) (r := 5/6)
      (cb := 47599/625000) (tb := 3/5) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 5/6) (r := 13/15)
      (cb := 779603/10000000) (tb := 27639/50000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 13/15) (r := 9/10)
      (cb := 797789/10000000) (tb := 49889/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 9/10) (r := 14/15)
      (cb := 163227/2000000) (tb := 43589/100000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 14/15) (r := 29/30)
      (cb := 834633/10000000) (tb := 17951/50000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  · exact absurd (hv.trans (split_interval_bound hc hs hst (l := 29/30) (r := 1/1)
      (cb := 426639/5000000) (tb := 6401/25000) (by norm_num)
      (by push_cast at hl; linarith) (by push_cast at hr; linarith) hγ0 hγ ha0 ha hU hb0 hb hq
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)

end MaxQSub.General
