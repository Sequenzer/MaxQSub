import MaxQSub.General.Transposition

namespace MaxQSub.General

section Recurrence

theorem growth_of_recursion {a : ℕ → ℝ} {t r : ℝ} (hr : 0 < r) (hrt : 1 ≤ r * (t - r))
    (ha : ∀ i, a (i + 2) = t * a (i + 1) - a i) (h0 : 0 < a 0) (h1 : r * a 0 ≤ a 1) (i : ℕ) :
    0 < a i ∧ r * a i ≤ a (i + 1) := by
  induction i with
  | zero => exact ⟨h0, h1⟩
  | succ i ih =>
    obtain ⟨hpos, hle⟩ := ih
    have htr : 0 < t - r := pos_of_mul_pos_right (zero_lt_one.trans_le hrt) hr.le
    refine ⟨(mul_pos hr hpos).trans_le hle, ?_⟩
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hle htr.le, mul_le_mul_of_nonneg_right hrt hpos.le]

theorem christoffelDarboux {e d : ℕ → ℝ} {y x : ℝ}
    (he : ∀ i, e (i + 2) = (x - 2) * e (i + 1) - e i)
    (hd : ∀ i, d (i + 2) = (y - 2) * d (i + 1) - d i)
    (h0 : e 0 * d 1 - e 1 * d 0 = (y - x) * (e 0 * d 0)) (j : ℕ) :
    e j * d (j + 1) - e (j + 1) * d j = (y - x) * ∑ i ∈ Finset.range (j + 1), e i * d i := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    rw [he, hd, Finset.sum_range_succ, mul_add, ← ih]
    ring

theorem drop_of_le {e d : ℕ → ℝ} {t t' : ℝ} (htt : t' ≤ t) {n : ℕ}
    (he : ∀ i, e (i + 2) = t' * e (i + 1) - e i) (hd : ∀ i, d (i + 2) = t * d (i + 1) - d i)
    (hepos : ∀ i, 0 < e i) (hdpos : ∀ i, 0 < d i)
    (h : t * (e (n + 1) * d n) ≤ t' * (e n * d (n + 1))) {j : ℕ} (hj : n ≤ j) :
    t * (e (j + 1) * d j) ≤ t' * (e j * d (j + 1)) := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have h1 := mul_pos (hepos j) (hdpos (j + 1))
    have h2 := mul_pos (hepos (j + 1)) (hdpos j)
    have key : t' * (e (j + 1) * d j) ≤ t * (e j * d (j + 1)) := by
      have := mul_le_mul_of_nonneg_right htt h2.le
      have := mul_le_mul_of_nonneg_right htt h1.le
      linarith
    rw [he, hd]
    linarith

end Recurrence

theorem max_mul_add_lt {a b h s t : ℝ} (ha : a * h + s < t) (hb : b * h + s < t) :
    max a b * h + s < t := by
  rcases max_choice a b with hab | hab <;> rwa [hab]

theorem isSpread_six : IsSpread (dimension (6 : ℝ)) (endedDimension 6) (933 / 250) (116 / 125) := by
  have hd := growth_of_recursion (a := dimension (6 : ℝ)) (t := 4) (r := 933 / 250) (by norm_num)
    (by norm_num) (fun i => by rw [dimension_succ_succ]; norm_num) (by norm_num [dimension])
    (by norm_num [dimension])
  have hl := growth_of_recursion (a := endedDimension (6 : ℝ)) (t := 4) (r := 933 / 250)
    (by norm_num) (by norm_num) (fun i => by rw [endedDimension_succ_succ]; norm_num)
    (by norm_num [endedDimension]) (by norm_num [endedDimension])
  have hle : ∀ i, endedDimension (6 : ℝ) i ≤ dimension 6 i := fun i => by
    cases i with
    | zero => norm_num [dimension, endedDimension]
    | succ i => linarith [dimension_eq_add (6 : ℝ) i, (hl i).1]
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
      (dimension_add 6 a b)
    linarith [mul_pos (hd (a + 1)).1 (hl (b + 1)).1]
  · rcases a with _ | a
    · simp only [endedDimension, zero_add, one_mul]
      linarith [(hl b).1]
    rcases b with _ | b
    · simp only [endedDimension, add_zero, mul_one]
      linarith [(hl (a + 1)).1]
    have := mul_le_of_growth (by norm_num) (hl a).1 (hl b).1 (hl a).2 (hl b).2
      (endedDimension_add 6 a b)
    linarith [mul_pos (hl (a + 1)).1 (hl (b + 1)).1]

variable {x : ℝ}

theorem upperBound_six_even (x : ℝ) (i : ℕ) :
    upperBound 6 x (2 * (i + 1)) = dimension 6 i * ((6 - x) * (16 - x) / 20) := by
  rw [upperBound, ite_eq_left (by simp), show 2 * (i + 1) / 2 - 1 = i by omega]
  norm_num

theorem upperBound_six_odd (x : ℝ) (i : ℕ) :
    upperBound 6 x (2 * i + 1) = x * (6 - x) / 6 * endedDimension 6 i := by
  rw [upperBound, ite_eq_right (by simp), show (2 * i + 1) / 2 = i by omega]
  ring

theorem lowerBound_six_even (x : ℝ) (i : ℕ) : lowerBound 6 x (upperBound 6 x) (2 * (i + 1)) =
    x * (6 - x) / 6 * endedDimension 6 i / doubledFactor 6 (i + 1) := by
  rw [lowerBound, ite_eq_left (by simp), show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
    show 2 * (i + 1) / 2 = i + 1 by omega, upperBound_six_odd]

theorem lowerBound_six_odd (x : ℝ) (i : ℕ) : lowerBound 6 x (upperBound 6 x) (2 * (i + 1) + 1) =
    x ^ 2 * (dimension 6 i * ((6 - x) * (16 - x) / 20)) / sharedFactor 6 (i + 1) := by
  rw [lowerBound, ite_eq_right (by simp), show 2 * (i + 1) + 1 - 1 = 2 * (i + 1) by omega,
    show (2 * (i + 1) + 1) / 2 = i + 1 by omega, upperBound_six_even]

theorem doubledFactor_six_ge (i : ℕ) : 577 / 1000 ≤ doubledFactor (6 : ℝ) (i + 1) := by
  have h := isSpread_six.l_pos i
  have : 2 * dimension (6 : ℝ) i / (6 * endedDimension 6 i) ≤ 423 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [isSpread_six.d_le_l i]
  rw [doubledFactor, Nat.add_sub_cancel]
  linarith

theorem sharedFactor_six_bounds (i : ℕ) :
    433 / 125 ≤ sharedFactor (6 : ℝ) (i + 1) ∧ sharedFactor (6 : ℝ) (i + 1) ≤ 6 := by
  have h := isSpread_six.l_pos i
  have h' := isSpread_six.d_pos (i + 1)
  have : 2 * 6 * endedDimension (6 : ℝ) i / dimension 6 (i + 1) ≤ 317 / 125 := by
    rw [div_le_div_iff₀ h' (by norm_num), dimension_eq_add]
    linarith [isSpread_six.l_growth i]
  rw [sharedFactor, Nat.add_sub_cancel]
  have h0 : 0 < 2 * 6 * endedDimension (6 : ℝ) i / dimension 6 (i + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem odd_gap_six (x : ℝ) (j : ℕ) : (dimensionRatio 6 x j - dimensionRatio 6 x (j + 1)) ^ 2 /
    (1 / dimension 6 j - 1 / dimension 6 (j + 1)) =
      ((6 - x) * ∑ i ∈ Finset.range (j + 1), dimension x i * dimension 6 i) ^ 2 /
        (dimension 6 j * dimension 6 (j + 1) * (dimension 6 (j + 1) - dimension 6 j)) := by
  rw [dimensionRatio, dimensionRatio, gap_eq (isSpread_six.d_pos j)
    (dimension_lt_succ (by norm_num) j), christoffelDarboux (dimension_succ_succ x)
      (dimension_succ_succ 6) (by simp only [dimension]; ring)]

theorem even_gap_six (x : ℝ) (j : ℕ) : (endedRatio 6 x j - endedRatio 6 x (j + 1)) ^ 2 /
    (1 / endedDimension 6 j - 1 / endedDimension 6 (j + 1)) =
      ((6 - x) * ∑ i ∈ Finset.range (j + 1), endedDimension x i * endedDimension 6 i) ^ 2 /
        (endedDimension 6 j * endedDimension 6 (j + 1) *
          (endedDimension 6 (j + 1) - endedDimension 6 j)) := by
  rw [endedRatio, endedRatio, gap_eq (isSpread_six.l_pos j)
    (endedDimension_lt_succ (by norm_num) j), christoffelDarboux (endedDimension_succ_succ x)
      (endedDimension_succ_succ 6) (by simp only [endedDimension]; ring)]

theorem not_oddComparison_six_three (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (upperBound 6 x) 3 := by
  rw [OddComparison, ite_eq_right (by decide), not_le, odd_gap_six,
    show lowerBound 6 x (upperBound 6 x) 3 = _ from lowerBound_six_odd x 0,
    show upperBound 6 x 3 = _ from upperBound_six_odd x 1,
    show upperBound 6 x (3 + 2) = _ from upperBound_six_odd x 2,
    show lowerBound 6 x (upperBound 6 x) (3 + 2) = _ from lowerBound_six_odd x 1]
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  refine max_mul_add_lt ?_ ?_ <;>
    · norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor]
      rw [← sub_pos]
      ring_nf
      positivity

theorem not_oddComparison_six_four (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (upperBound 6 x) 4 := by
  rw [OddComparison, ite_eq_left (by decide), not_le, odd_gap_six,
    show lowerBound 6 x (upperBound 6 x) 4 = _ from lowerBound_six_even x 1,
    show upperBound 6 x 4 = _ from upperBound_six_even x 1,
    show upperBound 6 x (4 + 2) = _ from upperBound_six_even x 2,
    show lowerBound 6 x (upperBound 6 x) (4 + 2) = _ from lowerBound_six_even x 2]
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  refine max_mul_add_lt ?_ ?_ <;>
    · norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor]
      rw [← sub_pos]
      ring_nf
      positivity

theorem not_oddComparison_six_five (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ OddComparison 6 x (upperBound 6 x) 5 := by
  rw [OddComparison, ite_eq_right (by decide), not_le, odd_gap_six,
    show lowerBound 6 x (upperBound 6 x) 5 = _ from lowerBound_six_odd x 1,
    show upperBound 6 x 5 = _ from upperBound_six_odd x 2,
    show upperBound 6 x (5 + 2) = _ from upperBound_six_odd x 3,
    show lowerBound 6 x (upperBound 6 x) (5 + 2) = _ from lowerBound_six_odd x 2]
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  refine max_mul_add_lt ?_ ?_ <;>
    · norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor]
      rw [← sub_pos]
      ring_nf
      positivity

theorem not_evenComparison_six_four (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (upperBound 6 x) 4 := by
  have hshared := (sharedFactor_six_bounds 0).1
  have hop := operatorBound_sq_le (N := 6) (m := 4)
    (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared)
      (evenMass_bounds (by norm_num) 3).1).le (isSpread_six.d_pos 4)
  rw [show sharedLength 4 = 1 from rfl] at hop
  have hφ : 1 - dimensionRatio 6 x 1 ^ 2 = (6 - x) * (x + 4) / 25 := by
    simp only [dimensionRatio, dimension]
    ring
  rw [EvenComparison, ite_eq_left (by decide), ite_eq_left (by decide), not_le,
    show (6 : ℝ) ^ 2 * evenMass 6 4 = 6 ^ 2 * evenMass 6 (3 + 1) from rfl,
    show endedRatio 6 x 4 = endedRatio 6 x (3 + 1) from rfl,
    show endedRatio 6 x (4 - 1) = endedRatio 6 x 3 from rfl,
    even_left_eq (by norm_num), even_gap_six, hφ,
    show upperBound 6 x 4 = _ from upperBound_six_even x 1,
    show upperBound 6 x (4 - 1) = _ from upperBound_six_odd x 1]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop (mul_nonneg
    (by exact div_nonneg (sq_nonneg x) (le_trans (by norm_num) hshared)) (sq_nonneg _))) _) ?_
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor, evenMass]
  rw [← sub_pos]
  ring_nf
  positivity

theorem not_evenComparison_six_five (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (upperBound 6 x) 5 := by
  have hshared := (sharedFactor_six_bounds 2).1
  have hop := operatorBound_sq_le (N := 6) (m := 5)
    (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared)
      (evenMass_bounds (by norm_num) 4).1).le (isSpread_six.d_pos 5)
  rw [show sharedLength 5 = 3 from rfl] at hop
  rw [EvenComparison, ite_eq_right (by decide), ite_eq_right (by decide), not_le,
    show (6 : ℝ) ^ 2 * evenMass 6 5 = 6 ^ 2 * evenMass 6 (4 + 1) from rfl,
    show endedRatio 6 x 5 = endedRatio 6 x (4 + 1) from rfl,
    show endedRatio 6 x (5 - 1) = endedRatio 6 x 4 from rfl,
    even_left_eq (by norm_num), even_gap_six,
    show upperBound 6 x 5 = _ from upperBound_six_odd x 2,
    show upperBound 6 x (5 - 1) = _ from upperBound_six_even x 1,
    show upperBound 6 x (5 + 2) = _ from upperBound_six_odd x 3,
    show lowerBound 6 x (upperBound 6 x) (5 + 2) = _ from lowerBound_six_odd x 2]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop (mul_nonneg
    (by exact one_div_nonneg.2 (le_trans (by norm_num) (doubledFactor_six_ge 1))) (sq_nonneg _))) _) ?_
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor, evenMass]
  rw [← sub_pos]
  ring_nf
  positivity

theorem not_evenComparison_six_six (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (upperBound 6 x) 6 := by
  have hshared := (sharedFactor_six_bounds 1).1
  have hop := operatorBound_sq_le (N := 6) (m := 6)
    (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared)
      (evenMass_bounds (by norm_num) 5).1).le (isSpread_six.d_pos 6)
  rw [show sharedLength 6 = 2 from rfl] at hop
  have hφ : 1 - dimensionRatio 6 x 1 ^ 2 = (6 - x) * (x + 4) / 25 := by
    simp only [dimensionRatio, dimension]
    ring
  rw [EvenComparison, ite_eq_left (by decide), ite_eq_left (by decide), not_le,
    show (6 : ℝ) ^ 2 * evenMass 6 6 = 6 ^ 2 * evenMass 6 (5 + 1) from rfl,
    show endedRatio 6 x 6 = endedRatio 6 x (5 + 1) from rfl,
    show endedRatio 6 x (6 - 1) = endedRatio 6 x 5 from rfl,
    even_left_eq (by norm_num), even_gap_six, hφ,
    show upperBound 6 x 6 = _ from upperBound_six_even x 2,
    show upperBound 6 x (6 - 1) = _ from upperBound_six_odd x 2]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop (mul_nonneg
    (by exact div_nonneg (sq_nonneg x) (le_trans (by norm_num) hshared)) (sq_nonneg _))) _) ?_
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor, evenMass]
  rw [← sub_pos]
  ring_nf
  positivity

theorem not_evenComparison_six_seven (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    ¬ EvenComparison 6 x (upperBound 6 x) 7 := by
  have hshared := (sharedFactor_six_bounds 3).1
  have hop := operatorBound_sq_le (N := 6) (m := 7)
    (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared)
      (evenMass_bounds (by norm_num) 6).1).le (isSpread_six.d_pos 7)
  rw [show sharedLength 7 = 4 from rfl] at hop
  rw [EvenComparison, ite_eq_right (by decide), ite_eq_right (by decide), not_le,
    show (6 : ℝ) ^ 2 * evenMass 6 7 = 6 ^ 2 * evenMass 6 (6 + 1) from rfl,
    show endedRatio 6 x 7 = endedRatio 6 x (6 + 1) from rfl,
    show endedRatio 6 x (7 - 1) = endedRatio 6 x 6 from rfl,
    even_left_eq (by norm_num), even_gap_six,
    show upperBound 6 x 7 = _ from upperBound_six_odd x 3,
    show upperBound 6 x (7 - 1) = _ from upperBound_six_even x 2,
    show upperBound 6 x (7 + 2) = _ from upperBound_six_odd x 4,
    show lowerBound 6 x (upperBound 6 x) (7 + 2) = _ from lowerBound_six_odd x 3]
  refine lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hop (mul_nonneg
    (by exact one_div_nonneg.2 (le_trans (by norm_num) (doubledFactor_six_ge 2))) (sq_nonneg _))) _) ?_
  have hδ : 0 < 6 - x := by linarith
  generalize 6 - x = δ at hδ ⊢
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [Finset.sum_range_succ, dimension, endedDimension, sharedFactor, doubledFactor, evenMass]
  rw [← sub_pos]
  ring_nf
  positivity

theorem dimension_growth_left (hx : 237 / 50 ≤ x) (i : ℕ) :
    0 < dimension x i ∧ 23 / 10 * dimension x i ≤ dimension x (i + 1) :=
  growth_of_recursion (by norm_num) (by linarith) (dimension_succ_succ x)
    (by norm_num [dimension]) (by simp only [dimension]; linarith) i

theorem endedDimension_growth_left (hx : 237 / 50 ≤ x) (i : ℕ) :
    0 < endedDimension x i ∧ 23 / 10 * endedDimension x i ≤ endedDimension x (i + 1) :=
  growth_of_recursion (by norm_num) (by linarith) (endedDimension_succ_succ x)
    (by norm_num [endedDimension]) (by simp only [endedDimension]; linarith) i

theorem odd_gap_six_ge (hx : 237 / 50 ≤ x) (hx' : x < 6) {j : ℕ} (hj : 5 ≤ j) :
    ((6 - x) / 4) ^ 2 * 19 ≤ (dimensionRatio 6 x (j + 1) - dimensionRatio 6 x (j + 1 + 1)) ^ 2 /
      (1 / dimension 6 (j + 1) - 1 / dimension 6 (j + 1 + 1)) := by
  have hd := isSpread_six.d_pos
  have he := fun i => (dimension_growth_left hx i).1
  have hdrop := drop_of_le (t := 4) (t' := x - 2) (n := 1) (by linarith)
    (dimension_succ_succ x) (fun i => by rw [dimension_succ_succ]; norm_num) he hd
    (by simp only [dimension]; nlinarith) (show 1 ≤ j + 1 by omega)
  refine le_trans ?_ (gap_ge_of_fall (θ := (6 - x) / 4) (by linarith) (he _) (hd _)
    (dimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 23 / 10) (t := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => (dimension_growth_left hx i).2)
    (fun i => by linarith [dimension_succ_le (y := 6) (by norm_num) i]) ?_ hj
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [dimension]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem even_gap_six_ge (hx : 237 / 50 ≤ x) (hx' : x < 6) {j : ℕ} (hj : 6 ≤ j) :
    ((6 - x) / 4) ^ 2 * 16 ≤ (endedRatio 6 x (j + 1) - endedRatio 6 x (j + 1 + 1)) ^ 2 /
      (1 / endedDimension 6 (j + 1) - 1 / endedDimension 6 (j + 1 + 1)) := by
  have hd := isSpread_six.l_pos
  have he := fun i => (endedDimension_growth_left hx i).1
  have hdrop := drop_of_le (t := 4) (t' := x - 2) (n := 0) (by linarith)
    (endedDimension_succ_succ x) (fun i => by rw [endedDimension_succ_succ]; norm_num) he hd
    (by simp only [endedDimension]; linarith) (Nat.zero_le (j + 1))
  refine le_trans ?_ (gap_ge_of_fall (θ := (6 - x) / 4) (by linarith) (he _) (hd _)
    (endedDimension_lt_succ (by norm_num) _) (by linarith))
  gcongr
  rw [le_div_iff₀ (hd _)]
  refine square_growth (r := 23 / 10) (t := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) he (fun i => (endedDimension_growth_left hx i).2)
    (fun i => by linarith [endedDimension_succ_le (y := 6) (by norm_num) (i + 1)]) ?_ hj
  obtain ⟨v, rfl⟩ : ∃ v, x = 237 / 50 + v := ⟨x - 237 / 50, by ring⟩
  have hv : 0 ≤ v := by linarith
  norm_num [endedDimension]
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem lowerBound_six_even_le (hx : 237 / 50 ≤ x) (hx' : x < 6) (i : ℕ) :
    lowerBound 6 x (upperBound 6 x) (2 * (i + 1)) ≤ x * (6 - x) / 6 / (577 / 1000) * endedDimension 6 i := by
  have h := isSpread_six.l_pos i
  have hδ : 0 < 6 - x := by linarith
  have hx0 : 0 < x := by linarith
  rw [lowerBound_six_even]
  calc _ ≤ x * (6 - x) / 6 * endedDimension 6 i / (577 / 1000) := by
        gcongr
        exact doubledFactor_six_ge i
    _ = _ := by ring

theorem lowerBound_six_odd_le (hx' : x < 6) (i : ℕ) :
    lowerBound 6 x (upperBound 6 x) (2 * (i + 1) + 1) ≤
      x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) * dimension 6 i := by
  have h := isSpread_six.d_pos i
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  rw [lowerBound_six_odd]
  calc _ ≤ x ^ 2 * (dimension 6 i * ((6 - x) * (16 - x) / 20)) / (433 / 125) := by
        gcongr
        exact (sharedFactor_six_bounds i).1
    _ = _ := by ring

theorem odd_even_constant_six (hx' : x < 6) :
    x * (6 - x) / 6 / (577 / 1000) * ((6 - x) * (16 - x) / 20) / (116 / 125) *
      (1 + 1 / (933 / 250)) < ((6 - x) / 4) ^ 2 * 19 := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h : x * (16 - x) ≤ 60 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x * (16 - x) * (1000 / 577 / 120 * (125 / 116) * (1183 / 933))) := by ring
    _ < (6 - x) ^ 2 * (19 / 16) := by gcongr; linarith
    _ = _ := by ring

theorem odd_odd_constant_six (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) * (x * (6 - x) / 6) / (116 / 125) *
      (1 + 1 / (933 / 250)) < ((6 - x) / 4) ^ 2 * 19 * (x ^ 2 / 6) := by
  have hδ : 0 < ((6 - x) * x) ^ 2 := by have : 0 < 6 - x := by linarith
                                        positivity
  have h : x * (16 - x) ≤ 60 := by nlinarith
  calc _ = ((6 - x) * x) ^ 2 *
        (x * (16 - x) * (125 / 433 / 120 * (125 / 116) * (1183 / 933))) := by ring
    _ < ((6 - x) * x) ^ 2 * (19 / 96) := by gcongr; linarith
    _ = _ := by ring

theorem even_even_constant_six (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    x ^ 2 * ((6 - x) * (16 - x) / 20) ^ 2 *
        ((1 + 1 / (933 / 250)) ^ 2 / (6 * (116 / 125 * (933 / 250))) +
          2 * (1 + 1 / (933 / 250)) / (433 / 125 * (116 / 125 * (933 / 250) ^ 2))) +
      x * (6 - x) / 6 * ((6 - x) * (x + 4) / 25) * 4 / (116 / 125) <
        ((6 - x) / 4) ^ 2 * 16 * (x ^ 2 / 6) := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h1 : (16 - x) ^ 2 ≤ 127 := by nlinarith
  have h2 : x ^ 2 * (16 - x) ^ 2 ≤ x ^ 2 * 127 := by gcongr
  have h3 : x * (x + 4) ≤ 37 / 20 * x ^ 2 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x ^ 2 * (16 - x) ^ 2 / 400 *
        ((1183 / 933) ^ 2 / (6 * (116 / 125 * (933 / 250))) +
          2 * (1183 / 933) / (433 / 125 * (116 / 125 * (933 / 250) ^ 2))) +
            x * (x + 4) * (4 * 125 / 116 / 150)) := by ring
    _ < (6 - x) ^ 2 * (x ^ 2 / 6) := by
        gcongr
        have : 0 < x ^ 2 := by positivity
        linarith
    _ = _ := by ring

theorem even_odd_constant_six (hx : 237 / 50 ≤ x) (hx' : x < 6) :
    (x * (6 - x) / 6) ^ 2 / (577 / 1000) * ((1 + 2 / (933 / 250)) / (116 / 125)) +
      (6 - x) * (16 - x) / 20 * (x * (6 - x) / 6 + x ^ 2 * ((6 - x) * (16 - x) / 20) / (433 / 125) *
        ((1 + 1 / (933 / 250)) / (933 / 250))) / (116 / 125) <
        ((6 - x) / 4) ^ 2 * 16 * (x ^ 2 / 6) := by
  have hδ : 0 < (6 - x) ^ 2 := by have : 0 < 6 - x := by linarith
                                  positivity
  have h1 : (16 - x) ^ 2 ≤ 127 := by nlinarith
  have h2 : x ^ 2 * (16 - x) ^ 2 ≤ x ^ 2 * 127 := by gcongr
  have h3 : x * (16 - x) ≤ 12 / 5 * x ^ 2 := by nlinarith
  calc _ = (6 - x) ^ 2 * (x ^ 2 * (1000 / 577 / 36 * (1433 / 933) * (125 / 116)) +
        x * (16 - x) * (125 / 116 / 120) + x ^ 2 * (16 - x) ^ 2 *
          (125 / 433 / 400 * (125 / 116) * (1183 / 933) * (250 / 933))) := by ring
    _ < (6 - x) ^ 2 * (x ^ 2 / 6) := by
        gcongr
        have : 0 < x ^ 2 := by positivity
        linarith
    _ = _ := by ring

theorem not_oddComparison_six_even (hx : 237 / 50 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 1 ≤ i) :
    ¬ OddComparison 6 x (upperBound 6 x) (2 * (i + 2)) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  rw [OddComparison, ite_eq_left (by simp), mul_one, not_le]
  refine (lt_of_le_of_lt ?_ (odd_even_constant_six hx')).trans_le
    (odd_gap_six_ge hx hx' (show 5 ≤ 2 * i + 3 by omega))
  rw [show upperBound 6 x (2 * (i + 2) + 2) = _ from upperBound_six_even x (i + 2),
    show upperBound 6 x (2 * (i + 2)) = _ from upperBound_six_even x (i + 1)]
  refine isSpread_six.odd_even_bound (by positivity) ?_ i (lowerBound_six_even_le hx hx' (i + 1))
    (lowerBound_six_even_le hx hx' (i + 2))
  calc (6 - x) * (16 - x) / 20 ≤ (6 - x) * (x * (1000 / 577 / 6)) := by
        rw [mul_div_assoc]
        gcongr
        linarith
    _ = _ := by ring

theorem not_oddComparison_six_odd (hx : 237 / 50 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 1 ≤ i) :
    ¬ OddComparison 6 x (upperBound 6 x) (2 * (i + 2) + 1) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  rw [OddComparison, ite_eq_right (by simp), not_le]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (odd_odd_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (odd_gap_six_ge hx hx' (show 5 ≤ 2 * i + 4 by omega))
      (by positivity))
  rw [show 2 * (i + 2) + 1 + 2 = 2 * (i + 3) + 1 by ring, upperBound_six_odd, upperBound_six_odd]
  refine isSpread_six.odd_odd_bound (by positivity) ?_ i (lowerBound_six_odd_le hx' (i + 1))
    (lowerBound_six_odd_le hx' (i + 2))
  have h : 1 / 6 ≤ x * (16 - x) / 20 / (433 / 125) := by nlinarith
  calc x * (6 - x) / 6 = x * (6 - x) * (1 / 6) := by ring
    _ ≤ x * (6 - x) * (x * (16 - x) / 20 / (433 / 125)) := by gcongr
    _ = _ := by ring

theorem not_evenComparison_six_even (hx : 237 / 50 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 1 ≤ i) :
    ¬ EvenComparison 6 x (upperBound 6 x) (2 * (i + 3)) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 6) (by norm_num) (2 * i + 5)
  have hE := isSpread_six.l_pos (2 * i + 5)
  have hshared := (sharedFactor_six_bounds (i + 1)).1
  have hlen : sharedLength (2 * (i + 3)) = i + 2 := by
    rw [sharedLength, ite_eq_left (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 6) (m := 2 * (i + 3))
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared) hC).le)
    (isSpread_six.d_pos _)
  rw [hlen] at hop
  have hφ : 1 - dimensionRatio 6 x 1 ^ 2 = (6 - x) * (x + 4) / 25 := by
    simp only [dimensionRatio, dimension]
    ring
  rw [EvenComparison, ite_eq_left (by simp), ite_eq_left (by simp), not_le,
    show 2 * (i + 3) = 2 * i + 5 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_even_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (even_gap_six_ge hx hx' (show 6 ≤ 2 * i + 4 by omega))
      (by positivity))
  rw [show upperBound 6 x (2 * i + 5 + 1) = _ from upperBound_six_even x (i + 2),
    show upperBound 6 x (2 * i + 5) = _ from upperBound_six_odd x (i + 2), hφ,
    show (2 * i + 5 + 1) / 2 - 1 = i + 2 by omega, show (2 * i + 5 + 1) / 2 + 1 = i + 4 by omega]
  refine isSpread_six.even_even_bound (by norm_num) (by positivity) (by positivity) (by norm_num)
    hshared i ?_ hop (by linarith [dimension_succ_le (y := 6) (by norm_num) (i + 2)])
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ hE] at hC'
  linarith [show 6 * evenMass 6 (2 * (i + 3)) * endedDimension 6 (2 * i + 5) ≤ (1 : ℝ) from hC']

theorem not_evenComparison_six_odd (hx : 237 / 50 ≤ x) (hx' : x < 6) {i : ℕ} (hi : 2 ≤ i) :
    ¬ EvenComparison 6 x (upperBound 6 x) (2 * (i + 2) + 1) := by
  have hδ : 0 < 6 - x := by linarith
  have hδ' : 0 < 16 - x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨hC, hC'⟩ := evenMass_bounds (N := 6) (by norm_num) (2 * i + 4)
  have hshared := sharedFactor_six_bounds (i + 2)
  have hlen : sharedLength (2 * (i + 2) + 1) = i + 3 := by
    rw [sharedLength, ite_eq_right (by simp)]
    omega
  have hop := operatorBound_sq_le (N := 6) (m := 2 * (i + 2) + 1)
    (by rw [hlen]; exact (mul_pos ((by norm_num : (0 : ℝ) < 433 / 125).trans_le hshared.1) hC).le)
    (isSpread_six.d_pos _)
  rw [hlen] at hop
  rw [EvenComparison, ite_eq_right (by simp), ite_eq_right (by simp), not_le,
    show 2 * (i + 2) + 1 = 2 * i + 4 + 1 by ring, Nat.add_sub_cancel, even_left_eq (by norm_num)]
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ (even_odd_constant_six hx hx'))
    (mul_le_mul_of_nonneg_right (even_gap_six_ge hx hx' (show 6 ≤ 2 * i + 3 by omega))
      (by positivity))
  rw [show upperBound 6 x (2 * i + 4 + 1 + 2) = _ from upperBound_six_odd x (i + 3),
    show upperBound 6 x (2 * i + 4 + 1) = _ from upperBound_six_odd x (i + 2),
    show upperBound 6 x (2 * i + 4) = _ from upperBound_six_even x (i + 1),
    show (2 * i + 4) / 2 = i + 2 by omega]
  exact isSpread_six.even_odd_bound (by positivity) (by positivity) (by positivity)
    (by norm_num) (doubledFactor_six_ge (i + 1)) i
    (hop.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hshared.2 hC.le).trans hC') _))
    (lowerBound_six_odd_le hx' (i + 2))

theorem not_comparison_six (hx : 237 / 50 ≤ x) (hx' : x < 6) {k : ℕ} (hk : 7 ≤ k) :
    ¬ Comparison 6 x (upperBound 6 x) k := by
  rw [Comparison]
  split_ifs with hkeven
  · obtain ⟨m, rfl⟩ := hkeven.two_dvd
    rw [Nat.mul_div_cancel_left _ two_pos]
    obtain rfl | rfl | rfl | rfl | hm : m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m := by omega
    · exact not_evenComparison_six_four hx hx'
    · exact not_evenComparison_six_five hx hx'
    · exact not_evenComparison_six_six hx hx'
    · exact not_evenComparison_six_seven hx hx'
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
      exact not_evenComparison_six_even hx hx' (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_evenComparison_six_odd hx hx' (by omega)
  · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hkeven
    rw [show (2 * m + 1) / 2 = m by omega]
    obtain rfl | rfl | rfl | hm : m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m := by omega
    · exact not_oddComparison_six_three hx hx'
    · exact not_oddComparison_six_four hx hx'
    · exact not_oddComparison_six_five hx hx'
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_six_even hx hx' (by omega)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      exact not_oddComparison_six_odd hx hx' (by omega)

end MaxQSub.General
