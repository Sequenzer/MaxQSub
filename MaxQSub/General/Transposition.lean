import MaxQSub.General.Numeric

namespace MaxQSub.General

variable {N : ℝ}

theorem five_le (hN : 8 ≤ N) : 5 ≤ N := by linarith

theorem upperBound_even (hN : 8 ≤ N) (i : ℕ) :
    upperBound N (N - 2) (2 * (i + 1)) = dimension N i * (2 * (N - 3) / (N - 1)) := by
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  rw [upperBound, ite_eq_left (by simp), show 2 * (i + 1) / 2 - 1 = i by omega]
  congr 1
  field_simp
  ring

theorem upperBound_odd (hN : 8 ≤ N) (i : ℕ) :
    upperBound N (N - 2) (2 * i + 1) = 2 * (N - 2) / N * endedDimension N i := by
  have h : N ≠ 0 := by linarith
  rw [upperBound, ite_eq_right (by simp), show (2 * i + 1) / 2 = i by omega]
  congr 1
  field_simp
  ring

theorem dimension_le_ended (hN : 8 ≤ N) (i : ℕ) :
    (N - 3) * dimension N i ≤ (N - 2) * endedDimension N i := by
  cases i with
  | zero => simp only [dimension, endedDimension]; linarith
  | succ i =>
    rw [dimension_eq_add]
    linarith [(endedDimension_growth (by linarith : 4 ≤ N) i).2]

theorem ended_le_dimension_succ (hN : 8 ≤ N) (i : ℕ) :
    (N - 2) * endedDimension N i ≤ dimension N (i + 1) := by
  rw [dimension_eq_add]
  linarith [(endedDimension_growth (by linarith : 4 ≤ N) i).2]

theorem ended_le_dimension (hN : 8 ≤ N) (i : ℕ) : endedDimension N i ≤ dimension N i := by
  cases i with
  | zero => norm_num [dimension, endedDimension]
  | succ i => linarith [dimension_eq_add N i, endedDimension_pos (by linarith : 4 ≤ N) i]

theorem doubledFactor_ge (hN : 8 ≤ N) (i : ℕ) :
    (N - 1) * (N - 4) / (N * (N - 3)) ≤ doubledFactor N (i + 1) := by
  have h := endedDimension_pos (by linarith : 4 ≤ N) i
  have h3 : 0 < N - 3 := by linarith
  have h0 : 0 < N := by linarith
  have : 2 * dimension N i / (N * endedDimension N i) ≤ 2 * (N - 2) / (N * (N - 3)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (dimension_le_ended hN i) h0.le]
  have heq : (N - 1) * (N - 4) / (N * (N - 3)) = 1 - 2 * (N - 2) / (N * (N - 3)) := by
    field_simp
    ring
  rw [doubledFactor, Nat.add_sub_cancel, heq]
  linarith

theorem sharedFactor_bounds (hN : 8 ≤ N) (i : ℕ) :
    N * (N - 4) / (N - 2) ≤ sharedFactor N (i + 1) ∧ sharedFactor N (i + 1) ≤ N := by
  have h := endedDimension_pos (by linarith : 4 ≤ N) i
  have h' := dimension_pos (by linarith : 4 ≤ N) (i + 1)
  have h2 : 0 < N - 2 := by linarith
  have h0 : 0 < N := by linarith
  have : 2 * N * endedDimension N i / dimension N (i + 1) ≤ 2 * N / (N - 2) := by
    rw [div_le_div_iff₀ h' h2]
    nlinarith [mul_le_mul_of_nonneg_left (ended_le_dimension_succ hN i) h0.le]
  have heq : N * (N - 4) / (N - 2) = N - 2 * N / (N - 2) := by
    field_simp
    ring
  rw [sharedFactor, Nat.add_sub_cancel, heq]
  exact ⟨by linarith, by linarith [show 0 < 2 * N * endedDimension N i / dimension N (i + 1) by positivity]⟩

theorem lowerBound_even_le (hN : 8 ≤ N) (i : ℕ) : lowerBound N (N - 2) (2 * (i + 1)) ≤
    2 * (N - 2) * (N - 3) / ((N - 1) * (N - 4)) * endedDimension N i := by
  have h := endedDimension_pos (by linarith : 4 ≤ N) i
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  rw [lowerBound, ite_eq_left (by simp), show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
    show 2 * (i + 1) / 2 = i + 1 by omega, upperBound_odd hN]
  calc _ ≤ 2 * (N - 2) / N * endedDimension N i / ((N - 1) * (N - 4) / (N * (N - 3))) := by
        gcongr
        exact doubledFactor_ge hN i
    _ = _ := by field_simp

theorem lowerBound_odd_le (hN : 8 ≤ N) (i : ℕ) : lowerBound N (N - 2) (2 * (i + 1) + 1) ≤
    2 * (N - 3) * (N - 2) ^ 3 / (N * (N - 1) * (N - 4)) * dimension N i := by
  have h := dimension_pos (by linarith : 4 ≤ N) i
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  rw [lowerBound, ite_eq_right (by simp), show 2 * (i + 1) + 1 - 1 = 2 * (i + 1) by omega,
    show (2 * (i + 1) + 1) / 2 = i + 1 by omega, upperBound_even hN]
  calc _ ≤ (N - 2) ^ 2 * (dimension N i * (2 * (N - 3) / (N - 1))) / (N * (N - 4) / (N - 2)) := by
        gcongr
        exact (sharedFactor_bounds hN i).1
    _ = _ := by field_simp

theorem spread_pos (hN : 8 ≤ N) : 0 < (N - 2) * (N - 4) / (N - 3) ^ 2 := by
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  positivity

theorem dimension_spread (hN : 8 ≤ N) (a b : ℕ) : (N - 2) * (N - 4) / (N - 3) ^ 2 *
    (dimension N a * endedDimension N b) ≤ dimension N (a + b) := by
  have h3 : 0 < (N - 3) ^ 2 := by have : 0 < N - 3 := by linarith
                                  positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h3]
  linarith [dimension_mul_le (by linarith : 4 ≤ N) a b]

theorem endedDimension_spread (hN : 8 ≤ N) (a b : ℕ) : (N - 2) * (N - 4) / (N - 3) ^ 2 *
    (endedDimension N a * endedDimension N b) ≤ endedDimension N (a + b) := by
  have h3 : 0 < (N - 3) ^ 2 := by have : 0 < N - 3 := by linarith
                                  positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h3]
  linarith [endedDimension_mul_le (by linarith : 4 ≤ N) a b]

theorem isSpread (hN : 8 ≤ N) : IsSpread (dimension N) (endedDimension N) (N - 3)
    ((N - 2) * (N - 4) / (N - 3) ^ 2) := by
  have hN4 : 4 ≤ N := by linarith
  have h3 : 0 < N - 3 := by linarith
  refine ⟨by linarith, spread_pos hN, dimension_pos hN4, endedDimension_pos hN4,
    fun i => (dimension_growth hN4 i).2, fun i => (endedDimension_growth hN4 i).2,
    ended_le_dimension hN, fun i => ?_, dimension_spread hN, endedDimension_spread hN⟩
  rw [show 1 + 1 / (N - 3) = (N - 2) / (N - 3) by field_simp; ring, div_mul_eq_mul_div,
    le_div_iff₀ h3]
  linarith [dimension_le_ended hN i]

theorem dimension_lt_succ (hN : 5 ≤ N) (i : ℕ) : dimension N i < dimension N (i + 1) := by
  nlinarith [dimension_growth (by linarith : 4 ≤ N) i]

theorem endedDimension_lt_succ (hN : 5 ≤ N) (i : ℕ) :
    endedDimension N i < endedDimension N (i + 1) := by
  nlinarith [endedDimension_growth (by linarith : 4 ≤ N) i]

theorem odd_gap (hN : 8 ≤ N) (j : ℕ) : 4 * (N - 1) ^ 2 / (N - 2) ^ 2 ≤
    (dimensionRatio N (N - 2) (j + 4) - dimensionRatio N (N - 2) (j + 4 + 1)) ^ 2 /
      (1 / dimension N (j + 4) - 1 / dimension N (j + 4 + 1)) := by
  refine le_trans ?_ (gap_ge hN (dimension_pos (by linarith) _) (dimension_pos (by linarith) _)
    (dimension_lt_succ (five_le hN) _) (dimension_drop hN (j + 2)))
  gcongr
  exact dimension_square_ge hN j

theorem even_gap (hN : 8 ≤ N) (j : ℕ) : 4 * (N - 2) ^ 2 / (N - 2) ^ 2 ≤
    (endedRatio N (N - 2) (j + 4) - endedRatio N (N - 2) (j + 5)) ^ 2 /
      (1 / endedDimension N (j + 4) - 1 / endedDimension N (j + 5)) := by
  refine le_trans ?_ (gap_ge hN (endedDimension_pos (by linarith) _)
    (endedDimension_pos (by linarith) _) (endedDimension_lt_succ (five_le hN) _)
    (endedDimension_drop hN (j + 3)))
  gcongr
  exact endedDimension_square_ge hN j

theorem odd_even_constant (hN : 8 ≤ N) :
    2 * (N - 2) * (N - 3) / ((N - 1) * (N - 4)) * (2 * (N - 3) / (N - 1)) /
      ((N - 2) * (N - 4) / (N - 3) ^ 2) * (1 + 1 / (N - 3)) < 4 * (N - 1) ^ 2 / (N - 2) ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h1 : 0 < u + 8 - 1 := by linarith
  have h2 : 0 < u + 8 - 2 := by linarith
  have h3 : 0 < u + 8 - 3 := by linarith
  have h4 : 0 < u + 8 - 4 := by linarith
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem odd_odd_constant (hN : 8 ≤ N) :
    2 * (N - 3) * (N - 2) ^ 3 / (N * (N - 1) * (N - 4)) * (2 * (N - 2) / N) /
      ((N - 2) * (N - 4) / (N - 3) ^ 2) * (1 + 1 / (N - 3)) <
        4 * (N - 1) ^ 2 / (N - 2) ^ 2 * ((N - 2) ^ 2 / N) := by
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h1 : 0 < u + 8 - 1 := by linarith
  have h2 : 0 < u + 8 - 2 := by linarith
  have h3 : 0 < u + 8 - 3 := by linarith
  have h4 : 0 < u + 8 - 4 := by linarith
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem evenMass_bounds (hN : 5 ≤ N) (j : ℕ) :
    0 < evenMass N (j + 1) ∧ N * evenMass N (j + 1) ≤ 1 / endedDimension N j := by
  have h0 : 0 < N := by linarith
  have hE := endedDimension_pos (by linarith : 4 ≤ N)
  have hgap := one_div_lt_one_div_of_lt (hE j) (endedDimension_lt_succ hN j)
  rw [evenMass, Nat.add_sub_cancel]
  refine ⟨div_pos (sub_pos.2 hgap) h0, ?_⟩
  rw [mul_div_cancel₀ _ h0.ne']
  linarith [one_div_pos.2 (hE (j + 1))]

theorem operatorBound_sq_le {m : ℕ} (hs : 0 ≤ sharedFactor N (sharedLength m) * evenMass N m)
    (hd : 0 < dimension N m) : operatorBound N m ^ 2 ≤
      sharedFactor N (sharedLength m) * evenMass N m + 2 / dimension N m := by
  rw [operatorBound]
  set s := sharedFactor N (sharedLength m) * evenMass N m
  have h := Real.sq_sqrt hs
  have h' := Real.sq_sqrt (by positivity : 0 ≤ s + 4 / dimension N m)
  have h4 : 4 / dimension N m = 2 * (2 / dimension N m) := by ring
  nlinarith [sq_nonneg (√s - √(s + 4 / dimension N m))]

theorem even_left_eq (hN : 5 ≤ N) (x : ℝ) (j : ℕ) :
    x ^ 2 * (endedRatio N x j - endedRatio N x (j + 1)) ^ 2 /
      (N ^ 2 * evenMass N (j + 1)) = (endedRatio N x j - endedRatio N x (j + 1)) ^ 2 /
        (1 / endedDimension N j - 1 / endedDimension N (j + 1)) * (x ^ 2 / N) := by
  have h0 : N ≠ 0 := by linarith
  have hgap := sub_pos.2 (one_div_lt_one_div_of_lt (endedDimension_pos (by linarith : 4 ≤ N) j)
    (endedDimension_lt_succ hN j))
  rw [evenMass, Nat.add_sub_cancel]
  generalize 1 / endedDimension N j - 1 / endedDimension N (j + 1) = g at hgap ⊢
  field_simp

theorem even_even_constant (hN : 8 ≤ N) :
    (N - 2) ^ 2 * (2 * (N - 3) / (N - 1)) ^ 2 *
        ((1 + 1 / (N - 3)) ^ 2 / (N * (((N - 2) * (N - 4) / (N - 3) ^ 2) * (N - 3))) +
          2 * (1 + 1 / (N - 3)) / (N * (N - 4) / (N - 2) *
            (((N - 2) * (N - 4) / (N - 3) ^ 2) * (N - 3) ^ 2))) +
      2 * (N - 2) / N * (1 - ((N - 3) / (N - 1)) ^ 2) * (N - 2) /
        ((N - 2) * (N - 4) / (N - 3) ^ 2) <
        4 * (N - 2) ^ 2 / (N - 2) ^ 2 * ((N - 2) ^ 2 / N) := by
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h1 : 0 < u + 8 - 1 := by linarith
  have h2 : 0 < u + 8 - 2 := by linarith
  have h3 : 0 < u + 8 - 3 := by linarith
  have h4 : 0 < u + 8 - 4 := by linarith
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem even_odd_constant (hN : 8 ≤ N) :
    (2 * (N - 2) / N) ^ 2 / ((N - 1) * (N - 4) / (N * (N - 3))) *
        ((1 + 2 / (N - 3)) / ((N - 2) * (N - 4) / (N - 3) ^ 2)) +
      2 * (N - 3) / (N - 1) * (2 * (N - 2) / N + (2 * (N - 3) * (N - 2) ^ 3 / (N * (N - 1) * (N - 4))) *
        ((1 + 1 / (N - 3)) / (N - 3))) / ((N - 2) * (N - 4) / (N - 3) ^ 2) <
        4 * (N - 2) ^ 2 / (N - 2) ^ 2 * ((N - 2) ^ 2 / N) := by
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  have h1 : 0 < u + 8 - 1 := by linarith
  have h2 : 0 < u + 8 - 2 := by linarith
  have h3 : 0 < u + 8 - 3 := by linarith
  have h4 : 0 < u + 8 - 4 := by linarith
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem not_oddComparison_even (hN : 8 ≤ N) (i : ℕ) :
    ¬ OddComparison N (N - 2) (2 * (i + 2)) := by
  have hN4 : 4 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  rw [OddComparison, ite_eq_left (by simp), mul_one, not_le]
  refine (lt_of_le_of_lt ?_ (odd_even_constant hN)).trans_le (odd_gap hN (2 * i))
  rw [show upperBound N (N - 2) (2 * (i + 2) + 2) = _ from upperBound_even hN (i + 2),
    show upperBound N (N - 2) (2 * (i + 2)) = _ from upperBound_even hN (i + 1)]
  refine (isSpread hN).odd_even_bound (by positivity) ?_ i (lowerBound_even_le hN (i + 1))
    (lowerBound_even_le hN (i + 2))
  rw [div_le_div_iff₀ h1 (by positivity)]
  have : 0 < (N - 3) * (N - 1) := by positivity
  nlinarith

theorem not_oddComparison_odd (hN : 8 ≤ N) (i : ℕ) :
    ¬ OddComparison N (N - 2) (2 * (i + 2) + 1) := by
  have hN4 : 4 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  rw [OddComparison, ite_eq_right (by simp), not_le]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (odd_odd_constant hN))
    (mul_le_mul_of_nonneg_right (odd_gap hN (2 * i + 1)) (by positivity))
  rw [show 2 * (i + 2) + 1 + 2 = 2 * (i + 3) + 1 by ring, upperBound_odd hN, upperBound_odd hN]
  refine (isSpread hN).odd_odd_bound (by positivity) ?_ i (lowerBound_odd_le hN (i + 1))
    (lowerBound_odd_le hN (i + 2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (N - 1) * (N - 4) ≤ (N - 3) * (N - 2) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * N * (N - 2))
  linarith

theorem not_evenComparison_even (hN : 8 ≤ N) (i : ℕ) :
    ¬ EvenComparison N (N - 2) (2 * (i + 3)) := by
  have hN4 : 4 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (five_le hN) (2 * i + 5)
  have hE := endedDimension_pos hN4 (2 * i + 5)
  have hshared := sharedFactor_bounds hN (i + 1)
  have hlam : 0 < N * (N - 4) / (N - 2) := by positivity
  have hlen : sharedLength (2 * (i + 3)) = i + 2 := by
    rw [sharedLength, ite_eq_left (by simp)]
    omega
  have hop := operatorBound_sq_le (N := N) (m := 2 * (i + 3))
    (by rw [hlen]; exact (mul_pos (hlam.trans_le hshared.1) hC).le) (dimension_pos hN4 _)
  rw [hlen] at hop
  have hratio : dimensionRatio N (N - 2) 1 = (N - 3) / (N - 1) := by
    simp only [dimensionRatio, dimension]
    ring
  have hfall : 0 ≤ 1 - ((N - 3) / (N - 1)) ^ 2 := by
    have : (N - 3) / (N - 1) ≤ 1 := (div_le_one h1).2 (by linarith)
    have : 0 ≤ (N - 3) / (N - 1) := by positivity
    nlinarith
  rw [EvenComparison, ite_eq_left (by simp), ite_eq_left (by simp), not_le,
    show 2 * (i + 3) = 2 * i + 5 + 1 by ring, Nat.add_sub_cancel, even_left_eq (five_le hN)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_even_constant hN))
    (mul_le_mul_of_nonneg_right (even_gap hN (2 * i + 1)) (by positivity))
  rw [show upperBound N (N - 2) (2 * i + 5 + 1) = _ from upperBound_even hN (i + 2),
    show upperBound N (N - 2) (2 * i + 5) = _ from upperBound_odd hN (i + 2), hratio,
    show (2 * i + 5 + 1) / 2 - 1 = i + 2 by omega, show (2 * i + 5 + 1) / 2 + 1 = i + 4 by omega]
  refine (isSpread hN).even_even_bound h0 (by positivity) hfall hlam hshared.1 i ?_ hop
    (dimension_succ_le hN4 (i + 2))
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hE] at hC'
  linarith [show N * evenMass N (2 * (i + 3)) * endedDimension N (2 * i + 5) ≤ 1 from hC']

theorem not_evenComparison_odd (hN : 8 ≤ N) (i : ℕ) :
    ¬ EvenComparison N (N - 2) (2 * (i + 2) + 1) := by
  have hN4 : 4 ≤ N := by linarith
  have h0 : 0 < N := by linarith
  have h1 : 0 < N - 1 := by linarith
  have h2 : 0 < N - 2 := by linarith
  have h3 : 0 < N - 3 := by linarith
  have h4 : 0 < N - 4 := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (five_le hN) (2 * i + 4)
  have hshared := sharedFactor_bounds hN (i + 2)
  have hlam : 0 < N * (N - 4) / (N - 2) := by positivity
  have hlen : sharedLength (2 * (i + 2) + 1) = i + 3 := by
    rw [sharedLength, ite_eq_right (by simp)]
    omega
  have hop := operatorBound_sq_le (N := N) (m := 2 * (i + 2) + 1)
    (by rw [hlen]; exact (mul_pos (hlam.trans_le hshared.1) hC).le) (dimension_pos hN4 _)
  rw [hlen] at hop
  rw [EvenComparison, ite_eq_right (by simp), ite_eq_right (by simp), not_le,
    show 2 * (i + 2) + 1 = 2 * i + 4 + 1 by ring, Nat.add_sub_cancel, even_left_eq (five_le hN)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_odd_constant hN))
    (mul_le_mul_of_nonneg_right (even_gap hN (2 * i)) (by positivity))
  rw [show upperBound N (N - 2) (2 * i + 4 + 1 + 2) = _ from upperBound_odd hN (i + 3),
    show upperBound N (N - 2) (2 * i + 4 + 1) = _ from upperBound_odd hN (i + 2),
    show upperBound N (N - 2) (2 * i + 4) = _ from upperBound_even hN (i + 1),
    show (2 * i + 4) / 2 = i + 2 by omega]
  exact (isSpread hN).even_odd_bound (by positivity) (by positivity) (by positivity)
    (by positivity) (doubledFactor_ge hN (i + 1)) i
    (hop.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hshared.2 hC.le).trans hC') _))
    (lowerBound_odd_le hN (i + 2))

theorem dimension_eight_shift (u : ℝ) :
    dimension (u + 8) 1 = u + 7 ∧
      dimension (u + 8) 2 = u ^ 2 + 13 * u + 41 ∧
      dimension (u + 8) 3 = u ^ 3 + 19 * u ^ 2 + 118 * u + 239 ∧
      dimension (u + 8) 4 = u ^ 4 + 25 * u ^ 3 + 231 * u ^ 2 + 934 * u + 1393 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dimension] <;> ring

theorem endedDimension_eight_shift (u : ℝ) :
    endedDimension (u + 8) 1 = u + 6 ∧
      endedDimension (u + 8) 2 = u ^ 2 + 12 * u + 35 ∧
      endedDimension (u + 8) 3 = u ^ 3 + 18 * u ^ 2 + 106 * u + 204 ∧
      endedDimension (u + 8) 4 = u ^ 4 + 24 * u ^ 3 + 213 * u ^ 2 + 828 * u + 1189 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [endedDimension] <;> ring

theorem dimension_six_shift (u : ℝ) :
    dimension (u + 8 - 2) 1 = u + 5 ∧
      dimension (u + 8 - 2) 2 = u ^ 2 + 9 * u + 19 ∧
      dimension (u + 8 - 2) 3 = u ^ 3 + 13 * u ^ 2 + 54 * u + 71 ∧
      dimension (u + 8 - 2) 4 = u ^ 4 + 17 * u ^ 3 + 105 * u ^ 2 + 278 * u + 265 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dimension] <;> ring

theorem endedDimension_six_shift (u : ℝ) :
    endedDimension (u + 8 - 2) 1 = u + 4 ∧
      endedDimension (u + 8 - 2) 2 = u ^ 2 + 8 * u + 15 ∧
      endedDimension (u + 8 - 2) 3 = u ^ 3 + 12 * u ^ 2 + 46 * u + 56 ∧
      endedDimension (u + 8 - 2) 4 = u ^ 4 + 16 * u ^ 3 + 93 * u ^ 2 + 232 * u + 209 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [endedDimension] <;> ring

theorem gap_eq {a b d d' : ℝ} (hd : 0 < d) (hdd : d < d') :
    (a / d - b / d') ^ 2 / (1 / d - 1 / d') = (a * d' - b * d) ^ 2 / (d * d' * (d' - d)) := by
  have hd' : 0 < d' := hd.trans hdd
  have hsub : d' - d ≠ 0 := (sub_pos.2 hdd).ne'
  field_simp

theorem not_oddComparison_three (hN : 8 ≤ N) : ¬ OddComparison N (N - 2) 3 := by
  have hU2 := upperBound_even hN 0
  have hU3 := upperBound_odd hN 1
  have hU4 := upperBound_even hN 1
  have hU5 := upperBound_odd hN 2
  have hgap := gap_eq (a := dimension (N - 2) 3) (b := dimension (N - 2) 4)
    (dimension_pos (by linarith : 4 ≤ N) 3) (dimension_lt_succ (five_le hN) 3)
  have hL3 : lowerBound N (N - 2) 3 = (N - 2) ^ 2 * upperBound N (N - 2) 2 / sharedFactor N 1 := rfl
  have hL5 : lowerBound N (N - 2) 5 = (N - 2) ^ 2 * upperBound N (N - 2) 4 / sharedFactor N 2 := rfl
  have hshared1 : sharedFactor N 1 = N - 2 * N * endedDimension N 0 / dimension N 1 := rfl
  have hshared2 : sharedFactor N 2 = N - 2 * N * endedDimension N 1 / dimension N 2 := rfl
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  obtain ⟨d1, d2, d3, d4⟩ := dimension_eight_shift u
  obtain ⟨e1, e2, -, -⟩ := endedDimension_eight_shift u
  obtain ⟨-, -, x3, x4⟩ := dimension_six_shift u
  have s1 : sharedFactor (u + 8) 1 = (u + 8) * (u + 5) / (u + 7) := by
    rw [hshared1, d1, endedDimension]
    field_simp
    ring
  have s2 : sharedFactor (u + 8) 2 = (u + 8) * (u ^ 2 + 11 * u + 29) / (u ^ 2 + 13 * u + 41) := by
    rw [hshared2, d2, e1]
    field_simp
    ring
  simp only [Nat.reduceAdd, Nat.reduceMul, zero_add, mul_one] at hU2 hU3 hU4 hU5 hgap
  rw [OddComparison, ite_eq_right (by decide), not_le]
  simp only [dimensionRatio, Nat.reduceAdd, Nat.reduceSub]
  rw [hgap, hL3, hL5, hU2, hU3, hU4, hU5, s1, s2, d1, d2, d3, d4, e1, e2, x3, x4, dimension]
  have h1 : 0 < u + 8 - 1 := by linarith
  have h2 : 0 < u + 8 - 2 := by linarith
  have h3 : 0 < u + 8 - 3 := by linarith
  rcases max_choice ((u + 8 - 2) ^ 2 * (1 * (2 * (u + 8 - 3) / (u + 8 - 1))) /
    ((u + 8) * (u + 5) / (u + 7)) / (u ^ 2 + 13 * u + 41)) (2 * (u + 8 - 2) / (u + 8) * (u + 6) /
      (u ^ 3 + 19 * u ^ 2 + 118 * u + 239)) with h | h <;> rw [h]
  all_goals
    rw [show (u + 8 - 1) = u + 7 by ring, show u + 8 - 2 = u + 6 by ring,
      show u + 8 - 3 = u + 5 by ring, show u ^ 4 + 25 * u ^ 3 + 231 * u ^ 2 + 934 * u + 1393 -
        (u ^ 3 + 19 * u ^ 2 + 118 * u + 239) =
          u ^ 4 + 24 * u ^ 3 + 212 * u ^ 2 + 816 * u + 1154 by ring]
    field_simp
    rw [← sub_pos]
    ring_nf
    positivity

theorem not_evenComparison_four (hN : 8 ≤ N) : ¬ EvenComparison N (N - 2) 4 := by
  have hU3 := upperBound_odd hN 1
  have hU4 := upperBound_even hN 1
  have hleft := even_left_eq (five_le hN) (N - 2) 3
  have hgap := gap_eq (a := endedDimension (N - 2) 3) (b := endedDimension (N - 2) 4)
    (endedDimension_pos (by linarith : 4 ≤ N) 3) (endedDimension_lt_succ (five_le hN) 3)
  have hshared : sharedFactor N 1 = N - 2 * N * endedDimension N 0 / dimension N 1 := rfl
  have hmass : evenMass N 4 = (1 / endedDimension N 3 - 1 / endedDimension N 4) / N := rfl
  have hC := (evenMass_bounds (five_le hN) 3).1
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  obtain ⟨d1, d2, d3, d4⟩ := dimension_eight_shift u
  obtain ⟨e1, -, e3, e4⟩ := endedDimension_eight_shift u
  obtain ⟨x1, -, -, -⟩ := dimension_six_shift u
  obtain ⟨-, -, x3, x4⟩ := endedDimension_six_shift u
  have s1 : sharedFactor (u + 8) 1 = (u + 8) * (u + 5) / (u + 7) := by
    rw [hshared, d1, endedDimension]
    field_simp
    ring
  have hop := operatorBound_sq_le (N := u + 8) (m := 4)
    (by rw [show sharedLength 4 = 1 from rfl, s1]; positivity) (by rw [d4]; positivity)
  rw [show sharedLength 4 = 1 from rfl] at hop
  simp only [Nat.reduceAdd, Nat.reduceMul, mul_one] at hU3 hU4 hleft hgap
  rw [EvenComparison, ite_eq_left (by decide), ite_eq_left (by decide), not_le]
  simp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd]
  rw [hleft]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop (by
    rw [s1]; positivity)) _) ?_
  rw [endedRatio, endedRatio, hgap, hU3, hU4, dimensionRatio, hmass, s1, d1, d3, d4, e1, e3, e4,
    x1, x3, x4]
  rw [show (u + 8 - 1) = u + 7 by ring, show u + 8 - 2 = u + 6 by ring,
    show u + 8 - 3 = u + 5 by ring, show u ^ 4 + 24 * u ^ 3 + 213 * u ^ 2 + 828 * u + 1189 -
      (u ^ 3 + 18 * u ^ 2 + 106 * u + 204) =
        u ^ 4 + 23 * u ^ 3 + 195 * u ^ 2 + 722 * u + 985 by ring]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem not_comparison_of_eight_le (hN : 8 ≤ N) {k : ℕ} (hk : 7 ≤ k) :
    ¬ Comparison N (N - 2) k := by
  rw [Comparison]
  split_ifs with hkeven
  · obtain ⟨m, rfl⟩ := hkeven.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos]
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain rfl | hi : i = 2 ∨ 3 ≤ i := by omega
      · exact not_evenComparison_four hN
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
        exact not_evenComparison_even hN i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_evenComparison_odd hN i
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hkeven
    rw [show (2 * m + 1) / 2 = m by omega]
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_even hN i
    · obtain rfl | hi : i = 1 ∨ 2 ≤ i := by omega
      · exact not_oddComparison_three hN
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
        exact not_oddComparison_odd hN i

end MaxQSub.General
