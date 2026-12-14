import MaxQSub.General.Comparison
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace MaxQSub.General

section Recursions

variable {y : ℝ}

theorem dimension_succ_succ (y : ℝ) (i : ℕ) :
    dimension y (i + 2) = (y - 2) * dimension y (i + 1) - dimension y i := rfl

theorem endedDimension_succ_succ (y : ℝ) (i : ℕ) :
    endedDimension y (i + 2) = (y - 2) * endedDimension y (i + 1) - endedDimension y i := rfl

theorem dimension_growth (hy : 4 ≤ y) (i : ℕ) :
    0 < dimension y i ∧ (y - 3) * dimension y i ≤ dimension y (i + 1) := by
  induction i with
  | zero => simp only [dimension]; constructor <;> linarith
  | succ i ih =>
    obtain ⟨hpos, hle⟩ := ih
    have : dimension y i ≤ dimension y (i + 1) := by nlinarith
    refine ⟨by linarith, ?_⟩
    rw [dimension_succ_succ]
    linarith

theorem endedDimension_growth (hy : 4 ≤ y) (i : ℕ) :
    0 < endedDimension y i ∧ (y - 3) * endedDimension y i ≤ endedDimension y (i + 1) := by
  induction i with
  | zero => simp only [endedDimension]; constructor <;> linarith
  | succ i ih =>
    obtain ⟨hpos, hle⟩ := ih
    have : endedDimension y i ≤ endedDimension y (i + 1) := by nlinarith
    refine ⟨by linarith, ?_⟩
    rw [endedDimension_succ_succ]
    linarith

theorem dimension_pos (hy : 4 ≤ y) (i : ℕ) : 0 < dimension y i := (dimension_growth hy i).1

theorem endedDimension_pos (hy : 4 ≤ y) (i : ℕ) : 0 < endedDimension y i :=
  (endedDimension_growth hy i).1

theorem dimension_succ_le (hy : 4 ≤ y) (i : ℕ) :
    dimension y (i + 2) ≤ (y - 2) * dimension y (i + 1) := by
  rw [dimension_succ_succ]
  linarith [dimension_pos hy i]

theorem endedDimension_succ_le (hy : 4 ≤ y) (i : ℕ) :
    endedDimension y (i + 1) ≤ (y - 2) * endedDimension y i := by
  cases i with
  | zero => norm_num [endedDimension]
  | succ i =>
    rw [endedDimension_succ_succ]
    linarith [endedDimension_pos hy i]

theorem dimension_lt_succ (hy : 5 ≤ y) (i : ℕ) : dimension y i < dimension y (i + 1) := by
  nlinarith [dimension_growth (by linarith : 4 ≤ y) i]

theorem endedDimension_lt_succ (hy : 5 ≤ y) (i : ℕ) :
    endedDimension y i < endedDimension y (i + 1) := by
  nlinarith [endedDimension_growth (by linarith : 4 ≤ y) i]

theorem dimension_eq_add (y : ℝ) (i : ℕ) :
    dimension y (i + 1) = endedDimension y (i + 1) + endedDimension y i := by
  induction i using Nat.twoStepInduction with
  | zero => norm_num [dimension, endedDimension]; ring
  | one => norm_num [dimension, endedDimension]; ring
  | more i h h' =>
    rw [dimension_succ_succ, h, h', endedDimension_succ_succ y (i + 1),
      endedDimension_succ_succ y i]
    ring

theorem dimension_add (y : ℝ) (a b : ℕ) : dimension y (a + 1 + (b + 1)) =
    dimension y (a + 1) * endedDimension y (b + 1) - dimension y a * endedDimension y b := by
  induction b using Nat.twoStepInduction with
  | zero => simp only [endedDimension]; rw [show a + 1 + (0 + 1) = a + 2 from rfl, dimension_succ_succ]; ring
  | one =>
    simp only [endedDimension]
    rw [show a + 1 + (1 + 1) = a + 1 + 2 from rfl, dimension_succ_succ, dimension_succ_succ]
    ring
  | more b h h' =>
    rw [show a + 1 + (b + 2 + 1) = a + 1 + (b + 1) + 2 from rfl, dimension_succ_succ,
      endedDimension_succ_succ y (b + 1), endedDimension_succ_succ y b,
      show a + 1 + (b + 1) + 1 = a + 1 + (b + 1 + 1) from rfl, h, h',
      endedDimension_succ_succ y b]
    ring

theorem endedDimension_add (y : ℝ) (a b : ℕ) : endedDimension y (a + 1 + (b + 1)) =
    endedDimension y (a + 1) * endedDimension y (b + 1) -
      endedDimension y a * endedDimension y b := by
  induction b using Nat.twoStepInduction with
  | zero => rw [show a + 1 + (0 + 1) = a + 2 from rfl, endedDimension_succ_succ]; simp only [endedDimension.eq_1, zero_add, endedDimension.eq_2]; ring
  | one =>
    rw [show a + 1 + (1 + 1) = a + 1 + 2 from rfl, endedDimension_succ_succ,
      endedDimension_succ_succ, show (1 : ℕ) + 1 = 0 + 2 from rfl, endedDimension_succ_succ]
    simp only [endedDimension.eq_1, zero_add, endedDimension.eq_2]
    ring
  | more b h h' =>
    rw [show a + 1 + (b + 2 + 1) = a + 1 + (b + 1) + 2 from rfl, endedDimension_succ_succ,
      endedDimension_succ_succ y (b + 1), endedDimension_succ_succ y b,
      show a + 1 + (b + 1) + 1 = a + 1 + (b + 1 + 1) from rfl, h, h',
      endedDimension_succ_succ y b]
    ring

theorem mul_le_of_growth {r a a' b b' s : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (haa : r * a ≤ a') (hbb : r * b ≤ b') (hs : s = a' * b' - a * b) :
    (r ^ 2 - 1) * (a' * b') ≤ r ^ 2 * s := by
  have := mul_le_mul haa hbb (by positivity) ((by positivity : 0 ≤ r * a).trans haa)
  rw [hs]
  linarith

theorem dimension_mul_le (hy : 4 ≤ y) (a b : ℕ) :
    ((y - 3) ^ 2 - 1) * (dimension y a * endedDimension y b) ≤ (y - 3) ^ 2 * dimension y (a + b) := by
  rcases a with _ | a
  · have h : endedDimension y b ≤ dimension y b := by
      cases b with
      | zero => norm_num [dimension, endedDimension]
      | succ b => linarith [dimension_eq_add y b, endedDimension_pos hy b]
    simp only [dimension, zero_add, one_mul]
    nlinarith [endedDimension_pos hy b, sq_nonneg (y - 3)]
  rcases b with _ | b
  · simp only [endedDimension, add_zero, mul_one]
    nlinarith [dimension_pos hy (a + 1)]
  exact mul_le_of_growth (by linarith) (dimension_pos hy a) (endedDimension_pos hy b)
    (dimension_growth hy a).2 (endedDimension_growth hy b).2 (dimension_add y a b)

theorem endedDimension_mul_le (hy : 4 ≤ y) (a b : ℕ) :
    ((y - 3) ^ 2 - 1) * (endedDimension y a * endedDimension y b) ≤
      (y - 3) ^ 2 * endedDimension y (a + b) := by
  rcases a with _ | a
  · simp only [endedDimension, zero_add, one_mul]
    nlinarith [endedDimension_pos hy b]
  rcases b with _ | b
  · simp only [endedDimension, add_zero, mul_one]
    nlinarith [endedDimension_pos hy (a + 1)]
  exact mul_le_of_growth (by linarith) (endedDimension_pos hy a) (endedDimension_pos hy b)
    (endedDimension_growth hy a).2 (endedDimension_growth hy b).2 (endedDimension_add y a b)

end Recursions

structure IsSpread (d l : ℕ → ℝ) (r c : ℝ) : Prop where
  one_lt : 2 ≤ r
  c_pos : 0 < c
  d_pos : ∀ i, 0 < d i
  l_pos : ∀ i, 0 < l i
  d_growth : ∀ i, r * d i ≤ d (i + 1)
  l_growth : ∀ i, r * l i ≤ l (i + 1)
  l_le_d : ∀ i, l i ≤ d i
  d_le_l : ∀ i, d i ≤ (1 + 1 / r) * l i
  d_mul : ∀ a b, c * (d a * l b) ≤ d (a + b)
  l_mul : ∀ a b, c * (l a * l b) ≤ l (a + b)

theorem two_branch_bound {K q c r X a b R : ℝ} (hX : 0 < X) (hc : 0 < c) (hq : 0 ≤ q)
    (ha : a ≤ K / (c * X)) (hb : b ≤ K / (c * X)) (hR : b * R ≤ K * q / (c * r)) :
    max a b * (q * X) + b * R ≤ K * q / c * (1 + 1 / r) := by
  have : max a b * (q * X) ≤ K / (c * X) * (q * X) := by
    gcongr
    exact max_le ha hb
  have h1 : K / (c * X) * (q * X) = K * q / c := by field_simp
  have h2 : K * q / c * (1 + 1 / r) = K * q / c + K * q / (c * r) := by
    rw [mul_add, mul_one, mul_one_div, div_div]
  linarith

namespace IsSpread

variable {d l : ℕ → ℝ} {r c : ℝ}

theorem odd_even_bound (h : IsSpread d l r c) {q K R R' : ℝ} (hq : 0 ≤ q) (hK : q ≤ K) (i : ℕ)
    (hR : R ≤ K * l (i + 1)) (hR' : R' ≤ K * l (i + 2)) :
    max (R / d (2 * i + 3)) (d (i + 1) * q / d (2 * i + 4)) * (d (i + 2) * q) +
      d (i + 1) * q / d (2 * i + 4) * R' ≤ K * q / c * (1 + 1 / r) := by
  have hr : 0 < r := by linarith [h.one_lt]
  have hK0 := hq.trans hK
  have hc := h.c_pos
  have hP := h.d_mul (i + 2) (i + 1)
  have hQ := h.d_mul (i + 2) (i + 2)
  rw [show i + 2 + (i + 1) = 2 * i + 3 by ring] at hP
  rw [show i + 2 + (i + 2) = 2 * i + 4 by ring] at hQ
  have hD := h.d_pos (i + 1)
  have hD' := h.d_pos (i + 2)
  have hE' := h.l_pos (i + 2)
  have hDE : d (i + 1) ≤ l (i + 2) := by
    refine (h.d_le_l (i + 1)).trans (le_trans ?_ (h.l_growth (i + 1)))
    have : 1 / r ≤ 1 := (div_le_one hr).2 (by linarith [h.one_lt])
    have := h.l_pos (i + 1)
    gcongr
    linarith [h.one_lt]
  rw [mul_comm (d (i + 2)) q]
  refine two_branch_bound hD' hc hq ?_ ?_ ?_
  · rw [div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc R * (c * d (i + 2)) ≤ K * l (i + 1) * (c * d (i + 2)) := by gcongr
      _ = K * (c * (d (i + 2) * l (i + 1))) := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc d (i + 1) * q * (c * d (i + 2)) ≤ l (i + 2) * K * (c * d (i + 2)) := by gcongr
      _ = K * (c * (d (i + 2) * l (i + 2))) := by ring
      _ ≤ _ := by gcongr
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc d (i + 1) * q * R' * (c * r) ≤ d (i + 1) * q * (K * l (i + 2)) * (c * r) := by gcongr
      _ = K * q * (c * (r * d (i + 1) * l (i + 2))) := by ring
      _ ≤ K * q * (c * (d (i + 2) * l (i + 2))) := by gcongr; exact h.d_growth (i + 1)
      _ ≤ _ := by gcongr

theorem odd_odd_bound (h : IsSpread d l r c) {p K R R' : ℝ} (hp : 0 ≤ p) (hK : p ≤ K) (i : ℕ)
    (hR : R ≤ K * d (i + 1)) (hR' : R' ≤ K * d (i + 2)) :
    max (R / d (2 * i + 4)) (p * l (i + 2) / d (2 * i + 5)) * (p * l (i + 3)) +
      p * l (i + 2) / d (2 * i + 5) * R' ≤ K * p / c * (1 + 1 / r) := by
  have hr : 0 < r := by linarith [h.one_lt]
  have hK0 := hp.trans hK
  have hc := h.c_pos
  have hP := h.d_mul (i + 1) (i + 3)
  have hQ := h.d_mul (i + 3) (i + 2)
  rw [show i + 1 + (i + 3) = 2 * i + 4 by ring] at hP
  rw [show i + 3 + (i + 2) = 2 * i + 5 by ring] at hQ
  have hE := h.l_pos (i + 2)
  have hE' := h.l_pos (i + 3)
  refine two_branch_bound hE' hc hp ?_ ?_ ?_
  · rw [div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc R * (c * l (i + 3)) ≤ K * d (i + 1) * (c * l (i + 3)) := by gcongr
      _ = K * (c * (d (i + 1) * l (i + 3))) := by ring
      _ ≤ _ := by gcongr
  · rw [div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc p * l (i + 2) * (c * l (i + 3)) ≤ K * l (i + 2) * (c * d (i + 3)) := by
          gcongr
          exact h.l_le_d _
      _ = K * (c * (d (i + 3) * l (i + 2))) := by ring
      _ ≤ _ := by gcongr
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ (h.d_pos _) (by positivity)]
    calc p * l (i + 2) * R' * (c * r) ≤ p * l (i + 2) * (K * d (i + 2)) * (c * r) := by gcongr
      _ = K * p * (c * (r * d (i + 2) * l (i + 2))) := by ring
      _ ≤ K * p * (c * (d (i + 3) * l (i + 2))) := by gcongr; exact h.d_growth (i + 2)
      _ ≤ _ := by gcongr

theorem even_even_bound (h : IsSpread d l r c) {N p q x φ t lam lam₀ C op : ℝ} (hN : 0 < N)
    (hp : 0 ≤ p) (hφ : 0 ≤ φ) (hlam₀ : 0 < lam₀) (hlam : lam₀ ≤ lam) (i : ℕ)
    (hC : C ≤ 1 / (N * l (2 * i + 5))) (hop : op ^ 2 ≤ lam * C + 2 / d (2 * i + 6))
    (ht : d (i + 4) ≤ t * d (i + 3)) :
    x ^ 2 / lam * (d (i + 2) * q) ^ 2 * op ^ 2 +
        p * l (i + 2) * (d (i + 4) * φ) / d (2 * i + 5) ≤
      x ^ 2 * q ^ 2 * ((1 + 1 / r) ^ 2 / (N * (c * r)) +
        2 * (1 + 1 / r) / (lam₀ * (c * r ^ 2))) + p * φ * t / c := by
  have hr : 0 < r := by linarith [h.one_lt]
  have hc := h.c_pos
  have hlam' := hlam₀.trans_le hlam
  have hD := h.d_pos (i + 2)
  have hD3 := h.d_pos (i + 3)
  have hE := h.l_pos (i + 2)
  have hL := h.l_pos (2 * i + 5)
  have hQ := h.d_pos (2 * i + 6)
  have hL' : c * r * d (i + 2) ^ 2 ≤ (1 + 1 / r) ^ 2 * l (2 * i + 5) := by
    have hspread := h.l_mul (i + 2) (i + 3)
    rw [show i + 2 + (i + 3) = 2 * i + 5 by ring] at hspread
    calc _ ≤ c * r * ((1 + 1 / r) * l (i + 2)) ^ 2 := by gcongr; exact h.d_le_l _
      _ = (1 + 1 / r) ^ 2 * (c * (l (i + 2) * (r * l (i + 2)))) := by ring
      _ ≤ (1 + 1 / r) ^ 2 * (c * (l (i + 2) * l (i + 3))) := by gcongr; exact h.l_growth _
      _ ≤ _ := by gcongr
  have hQ' : c * r ^ 2 * d (i + 2) ^ 2 ≤ (1 + 1 / r) * d (2 * i + 6) := by
    have hspread := h.d_mul (i + 2) (i + 4)
    rw [show i + 2 + (i + 4) = 2 * i + 6 by ring] at hspread
    calc _ = c * r ^ 2 * (d (i + 2) * d (i + 2)) := by ring
      _ ≤ c * r ^ 2 * (d (i + 2) * ((1 + 1 / r) * l (i + 2))) := by gcongr; exact h.d_le_l _
      _ = (1 + 1 / r) * (c * (d (i + 2) * (r * (r * l (i + 2))))) := by ring
      _ ≤ (1 + 1 / r) * (c * (d (i + 2) * (r * l (i + 3)))) := by gcongr; exact h.l_growth _
      _ ≤ (1 + 1 / r) * (c * (d (i + 2) * l (i + 4))) := by gcongr; exact h.l_growth _
      _ ≤ _ := by gcongr
  refine add_le_add ?_ ?_
  · calc _ ≤ x ^ 2 / lam * (d (i + 2) * q) ^ 2 * (lam * C + 2 / d (2 * i + 6)) := by gcongr
      _ = x ^ 2 * q ^ 2 * (d (i + 2) ^ 2 * C +
          2 * d (i + 2) ^ 2 / (lam * d (2 * i + 6))) := by field_simp
      _ ≤ _ := by
            gcongr ?_ * (?_ + ?_)
            · calc _ ≤ d (i + 2) ^ 2 * (1 / (N * l (2 * i + 5))) := by gcongr
                _ ≤ _ := by
                    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
                    linarith [mul_le_mul_of_nonneg_left hL' hN.le]
            · calc _ ≤ 2 * d (i + 2) ^ 2 / (lam₀ * d (2 * i + 6)) := by gcongr
                _ ≤ _ := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    linarith [mul_le_mul_of_nonneg_left hQ' hlam₀.le]
  · rw [div_le_div_iff₀ (h.d_pos _) hc]
    have hspread := h.d_mul (i + 3) (i + 2)
    rw [show i + 3 + (i + 2) = 2 * i + 5 by ring] at hspread
    have ht0 : 0 ≤ t := by
      by_contra ht0
      nlinarith [h.d_pos (i + 4)]
    calc _ ≤ p * l (i + 2) * (t * d (i + 3) * φ) * c := by gcongr
      _ = p * φ * t * (c * (d (i + 3) * l (i + 2))) := by ring
      _ ≤ _ := by gcongr

theorem even_odd_bound (h : IsSpread d l r c) {p q K kap kap₀ R op : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hK : 0 ≤ K) (hkap₀ : 0 < kap₀) (hkap : kap₀ ≤ kap) (i : ℕ)
    (hop : op ^ 2 ≤ 1 / l (2 * i + 4) + 2 / d (2 * i + 5)) (hR : R ≤ K * d (i + 2)) :
    1 / kap * (p * l (i + 2)) ^ 2 * op ^ 2 +
        d (i + 1) * q * (p * l (i + 3) + R) / d (2 * i + 4) ≤
      p ^ 2 / kap₀ * ((1 + 2 / r) / c) + q * (p + K * ((1 + 1 / r) / r)) / c := by
  have hr : 0 < r := by linarith [h.one_lt]
  have hc := h.c_pos
  have hD := h.d_pos (i + 1)
  have hE := h.l_pos (i + 2)
  have hE3 := h.l_pos (i + 3)
  have hL := h.l_pos (2 * i + 4)
  have hQ := h.d_pos (2 * i + 5)
  have hL' := h.l_mul (i + 2) (i + 2)
  rw [show i + 2 + (i + 2) = 2 * i + 4 by ring] at hL'
  have hQ' : c * r * l (i + 2) ^ 2 ≤ d (2 * i + 5) := by
    have hspread := h.d_mul (i + 3) (i + 2)
    rw [show i + 3 + (i + 2) = 2 * i + 5 by ring] at hspread
    calc _ = c * (r * l (i + 2) * l (i + 2)) := by ring
      _ ≤ c * (d (i + 3) * l (i + 2)) := by
          gcongr
          exact (h.l_growth _).trans (h.l_le_d _)
      _ ≤ _ := hspread
  refine add_le_add ?_ ?_
  · calc _ ≤ 1 / kap₀ * (p * l (i + 2)) ^ 2 * (1 / l (2 * i + 4) + 2 / d (2 * i + 5)) := by gcongr
      _ = p ^ 2 / kap₀ * (l (i + 2) ^ 2 / l (2 * i + 4) +
          2 * l (i + 2) ^ 2 / d (2 * i + 5)) := by ring
      _ ≤ p ^ 2 / kap₀ * (1 / c + 2 / (c * r)) := by
            gcongr ?_ * (?_ + ?_)
            · rw [div_le_div_iff₀ hL hc]
              linarith
            · rw [div_le_div_iff₀ hQ (by positivity)]
              linarith
      _ = _ := by rw [add_div, div_div, mul_comm r]
  · rw [div_le_div_iff₀ (h.d_pos _) hc]
    have hspread := h.d_mul (i + 1) (i + 3)
    rw [show i + 1 + (i + 3) = 2 * i + 4 by ring] at hspread
    have hD2 : d (i + 2) ≤ (1 + 1 / r) / r * l (i + 3) := by
      refine (h.d_le_l (i + 2)).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_assoc]
      gcongr
      linarith [h.l_growth (i + 2)]
    calc _ ≤ d (i + 1) * q * (p * l (i + 3) + K * ((1 + 1 / r) / r * l (i + 3))) * c := by
            gcongr
            exact hR.trans (by gcongr)
      _ = q * (p + K * ((1 + 1 / r) / r)) * (c * (d (i + 1) * l (i + 3))) := by ring
      _ ≤ _ := by gcongr

end IsSpread

section Transposition

variable {N : ℝ}

theorem drop_of_recursion {e₀ e₁ d₀ d₁ : ℝ} (hN : 8 ≤ N) (hd : 0 < d₀)
    (he₀ : 0 < e₀) (he : e₁ ≤ (N - 4) * e₀) (hdd : (N - 3) * d₀ ≤ d₁) :
    (N - 2) * ((N - 4) * e₁ - e₀) * d₁ ≤ (N - 4) * e₁ * ((N - 2) * d₁ - d₀) := by
  have h1 : e₁ * d₀ * (N - 4) ≤ (N - 4) ^ 2 * (e₀ * d₀) := by
    have := mul_le_mul_of_nonneg_right he (mul_nonneg hd.le (by linarith : 0 ≤ N - 4))
    linarith
  have h2 : (N - 2) * (N - 3) * (e₀ * d₀) ≤ (N - 2) * (e₀ * d₁) := by
    have := mul_le_mul_of_nonneg_left hdd (mul_nonneg (by linarith : 0 ≤ N - 2) he₀.le)
    linarith
  have h3 : (N - 4) ^ 2 * (e₀ * d₀) ≤ (N - 2) * (N - 3) * (e₀ * d₀) := by
    gcongr ?_ * _
    nlinarith
  linarith

theorem dimension_drop (hN : 8 ≤ N) (i : ℕ) :
    (N - 2) * dimension (N - 2) (i + 3) * dimension N (i + 2) ≤
      (N - 4) * dimension (N - 2) (i + 2) * dimension N (i + 3) := by
  have := drop_of_recursion hN (dimension_pos (by linarith) (i + 1))
    (dimension_pos (y := N - 2) (by linarith) (i + 1))
    (by convert dimension_succ_le (y := N - 2) (by linarith) i using 2; ring) (dimension_growth (by linarith) (i + 1)).2
  rw [dimension_succ_succ (N - 2) (i + 1), dimension_succ_succ N (i + 1)]
  convert this using 3; ring

theorem endedDimension_drop (hN : 8 ≤ N) (i : ℕ) :
    (N - 2) * endedDimension (N - 2) (i + 2) * endedDimension N (i + 1) ≤
      (N - 4) * endedDimension (N - 2) (i + 1) * endedDimension N (i + 2) := by
  have := drop_of_recursion hN (endedDimension_pos (by linarith) i)
    (endedDimension_pos (y := N - 2) (by linarith) i)
    (by convert endedDimension_succ_le (y := N - 2) (by linarith) i using 2; ring)
    (endedDimension_growth (by linarith) i).2
  rw [endedDimension_succ_succ (N - 2) i, endedDimension_succ_succ N i]
  convert this using 3; ring

theorem gap_ge_of_fall {θ e e' d d' : ℝ} (hθ : 0 ≤ θ) (he : 0 < e) (hd : 0 < d) (hdd : d < d')
    (hfall : e' * d ≤ (1 - θ) * (e * d')) :
    θ ^ 2 * (e ^ 2 / d) ≤ (e / d - e' / d') ^ 2 / (1 / d - 1 / d') := by
  have hd' : 0 < d' := hd.trans hdd
  have hgap : 0 < 1 / d - 1 / d' := sub_pos.2 (one_div_lt_one_div_of_lt hd hdd)
  have hdiff : θ * (e / d) ≤ e / d - e' / d' := by
    have : e' / d' ≤ (1 - θ) * (e / d) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hd' hd]
      linarith
    linarith
  rw [le_div_iff₀ hgap]
  calc θ ^ 2 * (e ^ 2 / d) * (1 / d - 1 / d') ≤ θ ^ 2 * (e ^ 2 / d) * (1 / d) := by
        gcongr
        linarith [one_div_pos.2 hd']
    _ = (θ * (e / d)) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

theorem gap_ge (hN : 8 ≤ N) {e e' d d' : ℝ} (he : 0 < e) (hd : 0 < d) (hdd : d < d')
    (hdrop : (N - 2) * e' * d ≤ (N - 4) * e * d') :
    4 * (e ^ 2 / d) / (N - 2) ^ 2 ≤ (e / d - e' / d') ^ 2 / (1 / d - 1 / d') := by
  have hN2 : 0 < N - 2 := by linarith
  refine le_trans (le_of_eq (by field_simp; ring)) (gap_ge_of_fall (θ := 2 / (N - 2)) (by positivity) he hd hdd ?_)
  rw [show 1 - 2 / (N - 2) = (N - 4) / (N - 2) by field_simp; ring, div_mul_eq_mul_div,
    le_div_iff₀ hN2]
  linarith

theorem square_growth {g r t : ℝ} {n : ℕ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hrt : t ≤ r ^ 2)
    (ht : 0 ≤ t) {e d : ℕ → ℝ} (he : ∀ i, 0 < e i) (hee : ∀ i, r * e i ≤ e (i + 1))
    (hdd : ∀ i, d (i + 2) ≤ t * d (i + 1)) (hbase : g * d (n + 1) ≤ e (n + 1) ^ 2) {j : ℕ}
    (hj : n ≤ j) : g * d (j + 1) ≤ e (j + 1) ^ 2 := by
  induction j, hj using Nat.le_induction with
  | base => exact hbase
  | succ j _ ih =>
    calc g * d (j + 2) ≤ g * (t * d (j + 1)) := by gcongr; exact hdd j
      _ = t * (g * d (j + 1)) := by ring
      _ ≤ t * e (j + 1) ^ 2 := by gcongr
      _ ≤ r ^ 2 * e (j + 1) ^ 2 := by gcongr
      _ = (r * e (j + 1)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hr (he _).le) (hee _) 2

theorem dimension_square_ge (hN : 8 ≤ N) (j : ℕ) :
    (N - 1) ^ 2 ≤ dimension (N - 2) (j + 4) ^ 2 / dimension N (j + 4) := by
  rw [le_div_iff₀ (dimension_pos (by linarith) _)]
  refine square_growth (n := 3) (r := N - 5) (t := N - 2) (by positivity) (by linarith)
    (by nlinarith) (by linarith) (fun i => dimension_pos (by linarith) i)
    (fun i => by convert (dimension_growth (y := N - 2) (by linarith) i).2 using 2; ring)
    (fun i => dimension_succ_le (by linarith) i) ?_ (show 3 ≤ j + 3 by omega)
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  rw [← sub_nonneg]
  simp only [dimension]
  ring_nf
  positivity

theorem endedDimension_square_ge (hN : 8 ≤ N) (j : ℕ) :
    (N - 2) ^ 2 ≤ endedDimension (N - 2) (j + 4) ^ 2 / endedDimension N (j + 4) := by
  rw [le_div_iff₀ (endedDimension_pos (by linarith) _)]
  refine square_growth (n := 3) (r := N - 5) (t := N - 2) (by positivity) (by linarith)
    (by nlinarith) (by linarith) (fun i => endedDimension_pos (by linarith) i)
    (fun i => by convert (endedDimension_growth (y := N - 2) (by linarith) i).2 using 2; ring)
    (fun i => endedDimension_succ_le (by linarith) _) ?_ (show 3 ≤ j + 3 by omega)
  obtain ⟨u, rfl⟩ : ∃ u, N = u + 8 := ⟨N - 8, by ring⟩
  have hu : 0 ≤ u := by linarith
  rw [← sub_nonneg]
  simp only [endedDimension]
  ring_nf
  positivity

end Transposition

end MaxQSub.General
