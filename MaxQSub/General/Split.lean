import MaxQSub.General.Gram
import Mathlib.Analysis.InnerProductSpace.Basic

namespace MaxQSub.General

open scoped InnerProductSpace

section Raise

variable {N : ℕ} {E : Type*} [AddCommGroup E]

def raise (i : ℕ) (T : Word N → E) : Word N → E :=
  if i % 2 = 0 then single (i / 2) T else dup (i / 2) T

@[simp] theorem raise_even (x : ℕ) (T : Word N → E) : raise (2 * x) T = single x T := by
  simp [raise]

@[simp] theorem raise_odd (x : ℕ) (T : Word N → E) : raise (2 * x + 1) T = dup x T := by
  simp [raise, show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]

theorem raise_congr {T S : Word N → E} {n : ℕ} (i : ℕ) (h : ∀ J, J.length = n → T J = S J)
    {I : Word N} (hI : I.length = n + 1) : raise i T I = raise i S I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using single_congr h hI
  · simpa using dup_congr h hI

variable [Module ℂ E] (T : Word N → E) {I : Word N} {i j : ℕ}

def raiseL (i : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E := if i % 2 = 0 then singleL (i / 2) else dupL (i / 2)

theorem raiseL_apply (i : ℕ) : raiseL i T = raise i T := by
  unfold raiseL raise
  split_ifs <;> rfl

theorem raise_eq_zero {n : ℕ} (i : ℕ) (h : ∀ J, J.length = n → T J = 0) (hI : I.length = n + 1) :
    raise i T I = 0 := by
  rw [raise_congr (S := 0) i h hI, ← raiseL_apply, map_zero, Pi.zero_apply]

theorem lower_raise_self (h : i < 2 * I.length + 1) :
    lower i (raise i T) I = (weight N i : ℂ) • T I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa [weight] using cap_single_self T I (x := x) (by omega)
  · simpa [weight, Nat.add_mod] using merge_dup_self T I (x := x) (by omega)

omit [Module ℂ E] in
theorem lower_raise_succ (h : i < 2 * I.length) : lower i (raise (i + 1) T) I = T I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using cap_dup_self T I (x := x) (by omega)
  · simpa [show 2 * x + 1 + 1 = 2 * (x + 1) by ring] using
      merge_single_succ T I (x := x) (by omega)

omit [Module ℂ E] in
theorem lower_succ_raise (h : i < 2 * I.length) : lower (i + 1) (raise i T) I = T I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using merge_single_self T I (x := x) (by omega)
  · simpa [show 2 * x + 1 + 1 = 2 * (x + 1) by ring] using cap_dup_succ T I (x := x) (by omega)

theorem lower_raise_of_le (h : i ≤ j) : lower i (raise (j + 2) T) I = raise j (lower i T) I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨y, rfl | rfl⟩ := j.even_or_odd'
  · simpa [show 2 * y + 2 = 2 * (y + 1) by ring] using cap_single_of_le T I (by omega)
  · simpa [show 2 * y + 1 + 2 = 2 * (y + 1) + 1 by ring] using cap_dup_of_le T I (by omega)
  · simpa [show 2 * y + 2 = 2 * (y + 1) by ring] using merge_single_of_lt T I (by omega)
  · simp only [show 2 * y + 1 + 2 = 2 * (y + 1) + 1 by ring, lower_odd, raise_odd]
    rcases (show x ≤ y by omega).eq_or_lt with rfl | h
    exacts [merge_dup_succ_right T I x, merge_dup_of_lt T I h]

theorem lower_raise_of_ge (h : j ≤ i) : lower (i + 2) (raise j T) I = raise j (lower i T) I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨y, rfl | rfl⟩ := j.even_or_odd'
  · simpa [show 2 * x + 2 = 2 * (x + 1) by ring] using cap_single_of_ge T I (by omega)
  · simpa [show 2 * x + 2 = 2 * (x + 1) by ring] using cap_dup_of_gt T I (by omega)
  · simpa [show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring] using merge_single_of_ge T I (by omega)
  · simp only [show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring, lower_odd, raise_odd]
    rcases (show y ≤ x by omega).eq_or_lt with rfl | h
    exacts [merge_dup_succ_left T I y, merge_dup_of_gt T I h]

variable {T} {n : ℕ}

theorem lower_raise_of_killed {q : ℕ} (hT : IsKilled q n T) (hi : i ≤ q + 1) (hj : j ≤ q + 1)
    (hi' : i < 2 * n + 1) (hj' : j < 2 * n + 1) (hI : I.length = n) : lower j (raise i T) I =
      ((if i = j then (weight N j : ℂ) else 0) + (if i + 1 = j then 1 else 0) +
        if i = j + 1 then 1 else 0) • T I := by
  rcases lt_trichotomy i j with h | rfl | h
  · rcases (show i + 1 ≤ j by omega).eq_or_lt with rfl | h'
    · simp [lower_succ_raise T (I := I) (i := i) (by omega), show i ≠ i + 1 + 1 by omega]
    · obtain ⟨j, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
      rw [lower_raise_of_ge T (by omega),
        raise_eq_zero (n := n - 1) _ _ (fun J hJ => hT j (by omega) J (by omega)) (by omega)]
      simp [show i ≠ j + 2 by omega, show i ≠ j + 1 by omega, show i ≠ j + 2 + 1 by omega]
  · simp [lower_raise_self T (I := I) (i := i) (by omega)]
  · rcases (show j + 1 ≤ i by omega).eq_or_lt with rfl | h'
    · simp [lower_raise_succ T (I := I) (i := j) (by omega), show j + 1 + 1 ≠ j by omega]
    · obtain ⟨i, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
      rw [lower_raise_of_le T (by omega),
        raise_eq_zero (n := n - 1) _ _ (fun J hJ => hT j (by omega) J (by omega)) (by omega)]
      simp [show i + 2 ≠ j by omega, show i + 2 + 1 ≠ j by omega, show i + 2 ≠ j + 1 by omega]

end Raise

section Ladder

variable {N : ℕ}

noncomputable def ladder (N i : ℕ) : ℝ :=
  if i % 2 = 0 then dimension (N : ℝ) (i / 2) else -(N * endedDimension (N : ℝ) (i / 2))

theorem ladder_even (N x : ℕ) : ladder N (2 * x) = dimension (N : ℝ) x := by simp [ladder]

theorem ladder_odd (N x : ℕ) : ladder N (2 * x + 1) = -(N * endedDimension (N : ℝ) x) := by
  simp [ladder, show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]

theorem ladder_ne_zero (hN : 4 ≤ N) (i : ℕ) : ladder N i ≠ 0 := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [ladder_even]
    exact (dimension_pos hN' x).ne'
  · rw [ladder_odd]
    have := endedDimension_pos hN' x
    exact neg_ne_zero.2 (by positivity)

theorem ladder_zero : weight N 0 * ladder N 0 + ladder N 1 = 0 := by
  simp [weight, ladder, dimension, endedDimension]

theorem ladder_succ (i : ℕ) :
    ladder N i + weight N (i + 1) * ladder N (i + 1) + ladder N (i + 2) = 0 := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, ladder_even, ladder_odd, ladder_even,
      dimension_eq_mul_sub]
    simp [weight, Nat.add_mod]
    ring
  · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring,
      ladder_even, ladder_odd, ladder_odd, dimension_eq_add]
    simp [weight]
    ring

theorem weight_add_two_mul (i j : ℕ) : weight N (i + 2 * j) = weight N i := by simp [weight]

noncomputable def refillCoefficient (N p i : ℕ) : ℝ := ladder N (min i (2 * p - i)) / ladder N p

noncomputable def returnFactor (N p : ℕ) : ℝ := weight N p + 2 * (ladder N (p - 1) / ladder N p)

theorem refillCoefficient_self (hN : 4 ≤ N) (p : ℕ) : refillCoefficient N p p = 1 := by
  rw [refillCoefficient, show min p (2 * p - p) = p by omega, div_self (ladder_ne_zero hN p)]

theorem refillCoefficient_sum {p j : ℕ} (hp : 1 ≤ p) (hj : j < 2 * p + 1) (hN : 4 ≤ N) :
    weight N j * refillCoefficient N p j + (if j = 0 then 0 else refillCoefficient N p (j - 1)) +
      (if j + 1 < 2 * p + 1 then refillCoefficient N p (j + 1) else 0) =
        if j = p then returnFactor N p else 0 := by
  have low : ∀ i < p, weight N i * ladder N i + (if i = 0 then 0 else ladder N (i - 1)) +
      ladder N (i + 1) = 0 := fun i _ => by
    obtain _ | i := i
    · simpa using ladder_zero (N := N)
    · simpa [add_comm (weight N (i + 1) * _)] using ladder_succ (N := N) i
  have hne := ladder_ne_zero hN p
  simp only [refillCoefficient]
  rcases lt_trichotomy j p with h | rfl | h
  · have := low j h
    rw [ite_eq_left (show j + 1 < 2 * p + 1 by omega), ite_eq_right h.ne,
      show min j (2 * p - j) = j by omega, show min (j + 1) (2 * p - (j + 1)) = j + 1 by omega,
      show min (j - 1) (2 * p - (j - 1)) = j - 1 by omega]
    rcases eq_or_ne j 0 with rfl | h0
    · simp at this ⊢
      field_simp
      linarith
    · rw [ite_eq_right h0] at this ⊢
      field_simp
      linarith
  · rw [ite_eq_left (show j + 1 < 2 * j + 1 by omega), ite_eq_left rfl, ite_eq_right (by omega),
      show min j (2 * j - j) = j by omega, show min (j + 1) (2 * j - (j + 1)) = j - 1 by omega,
      show min (j - 1) (2 * j - (j - 1)) = j - 1 by omega, returnFactor, div_self hne]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, j = 2 * p - i := ⟨2 * p - j, by omega⟩
    have hi : i < p := by omega
    have := low i hi
    have hw : weight N (2 * p - i) = weight N i := by
      rw [← weight_add_two_mul i (p - i), show i + 2 * (p - i) = 2 * p - i by omega]
    rw [ite_eq_right h.ne', ite_eq_right (show 2 * p - i ≠ 0 by omega), hw,
      show min (2 * p - i) (2 * p - (2 * p - i)) = i by omega,
      show min (2 * p - i + 1) (2 * p - (2 * p - i + 1)) = i - 1 by omega,
      show min (2 * p - i - 1) (2 * p - (2 * p - i - 1)) = i + 1 by omega]
    rcases eq_or_ne i 0 with rfl | h0
    · simp at this ⊢
      field_simp
      linarith
    · rw [ite_eq_left (by omega)]
      rw [ite_eq_right h0] at this
      field_simp
      linarith

theorem returnFactor_even {i : ℕ} (hi : 1 ≤ i) : returnFactor N (2 * i) = sharedFactor (N : ℝ) i := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [returnFactor, show 2 * (i + 1) - 1 = 2 * i + 1 by omega, ladder_even, ladder_odd, sharedFactor]
  simp [weight]
  ring

theorem returnFactor_odd (i : ℕ) : returnFactor N (2 * i + 1) = doubledFactor (N : ℝ) (i + 1) := by
  rw [returnFactor, show 2 * i + 1 - 1 = 2 * i by omega, ladder_even, ladder_odd, doubledFactor]
  simp [weight, Nat.add_mod]
  ring

theorem returnFactor_pos (hN : 5 ≤ N) {p : ℕ} (hp : 1 ≤ p) : 0 < returnFactor N p := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨x, rfl | rfl⟩ := p.even_or_odd'
  · rw [returnFactor_even (by omega), sharedFactor]
    obtain ⟨x, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
    have h := endedDimension_lt_succ hN' x
    have hd := dimension_pos (by linarith : (4 : ℝ) ≤ N) (x + 1)
    rw [Nat.add_sub_cancel, sub_pos, div_lt_iff₀ hd, dimension_eq_add]
    nlinarith
  · rw [returnFactor_odd, doubledFactor, Nat.add_sub_cancel]
    have hl := endedDimension_pos (by linarith : (4 : ℝ) ≤ N) x
    have h := dimension_growth (by linarith : (4 : ℝ) ≤ N) x
    have := dimension_eq_mul_sub (N : ℝ) x
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith

end Ladder

section Fill

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {p n : ℕ} {T y : Word N → E}

noncomputable def refill (p : ℕ) (y : Word N → E) : Word N → E :=
  ∑ i ∈ Finset.range (2 * p + 1), (refillCoefficient N p i : ℂ) • raise i y

theorem lower_refill (hN : 4 ≤ N) (hy : IsKilled (2 * p - 1) n y) (hp : 1 ≤ p) (hpn : p ≤ n) {j : ℕ}
    (hj : j < 2 * p + 1) {I : Word N} (hI : I.length = n) :
    lower j (refill p y) I = if j = p then (returnFactor N p : ℂ) • y I else 0 := by
  rw [← lowerL_apply, refill, map_sum, Finset.sum_apply]
  simp only [map_smul, lowerL_apply, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.1 hi
    rw [lower_raise_of_killed hy (by omega) (by omega) (by omega) (by omega) hI]]
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← ite_zero_smul, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal,
    ← refillCoefficient_sum hp hj hN]
  congr 1
  simp only [mul_add, mul_ite, mul_one, Finset.sum_add_distrib]
  push_cast
  congr 1
  · congr 1
    · simp only [mul_zero]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hj), mul_comm]
    · obtain _ | j := j
      · simp
      · simp [Finset.sum_ite_eq', show j < 2 * p + 1 by omega]
  · simp [Finset.sum_ite_eq', apply_ite Complex.ofReal]

structure IsSplit (p n : ℕ) (T : Word N → E) : Prop where
  side : ∀ i < 2 * p + 1, i ≠ p → ∀ I, I.length = n → lower i T I = 0
  middle : IsKilled (2 * p - 1) n (lower p T)

noncomputable def lowerPart (p : ℕ) (T : Word N → E) : Word N → E :=
  (returnFactor N p : ℂ)⁻¹ • refill p (lower p T)

noncomputable def upperPart (p : ℕ) (T : Word N → E) : Word N → E := T - lowerPart p T

theorem isKilled_upperPart (hN : 5 ≤ N) (hp : 1 ≤ p) (hpn : p ≤ n) (hT : IsSplit p n T) :
    IsKilled (2 * p + 1) (n + 1) (upperPart p T) := by
  intro j hj I hI
  have hI : I.length = n := by omega
  have hθ : (returnFactor N p : ℂ) ≠ 0 := by exact_mod_cast (returnFactor_pos hN hp).ne'
  rw [← lowerL_apply, upperPart, lowerPart, map_sub, map_smul, lowerL_apply, lowerL_apply,
    Pi.sub_apply, Pi.smul_apply, lower_refill (by omega) hT.middle hp hpn hj hI]
  split_ifs with h
  · rw [h, inv_smul_smul₀ hθ, sub_self]
  · rw [hT.side j hj h I hI, smul_zero, sub_zero]

end Fill

section Dot

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p n i : ℕ}
  {T y b c : Word N → H}

noncomputable def dot (n : ℕ) (c b : Word N → H) : ℂ := ∑ I ∈ words N n, ⟪c I, b I⟫_ℂ

noncomputable def mass (n : ℕ) (c : Word N → H) : ℝ := ∑ I ∈ words N n, ‖c I‖ ^ 2

theorem dot_self (n : ℕ) (c : Word N → H) : dot n c c = mass n c := by
  simp [dot, mass, inner_self_eq_norm_sq_to_K]

omit [InnerProductSpace ℂ H] in
theorem mass_nonneg (n : ℕ) (c : Word N → H) : 0 ≤ mass n c := by
  unfold mass
  positivity

omit [InnerProductSpace ℂ H] in
theorem mass_congr {c' : Word N → H} (h : ∀ I, I.length = n → c I = c' I) : mass n c = mass n c' :=
  Finset.sum_congr rfl fun I hI => by rw [h I (mem_words.1 hI)]

theorem mass_smul (β : ℝ) (c : Word N → H) : mass n ((β : ℂ) • c) = β ^ 2 * mass n c := by
  simp only [mass, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem dot_congr {c' b' : Word N → H} (hc : ∀ I, I.length = n → c I = c' I)
    (hb : ∀ I, I.length = n → b I = b' I) : dot n c b = dot n c' b' :=
  Finset.sum_congr rfl fun I hI => by rw [hc I (mem_words.1 hI), hb I (mem_words.1 hI)]

theorem star_dot (n : ℕ) (c b : Word N → H) : star (dot n c b) = dot n b c := by
  simp [dot]

theorem dot_add_right (b' : Word N → H) : dot n c (b + b') = dot n c b + dot n c b' := by
  simp [dot, inner_add_right, Finset.sum_add_distrib]

theorem dot_sub_right (b' : Word N → H) : dot n c (b - b') = dot n c b - dot n c b' := by
  simp [dot, inner_sub_right]

theorem dot_smul_right (a : ℂ) : dot n c (a • b) = a * dot n c b := by
  simp [dot, inner_smul_right, Finset.mul_sum]

theorem dot_add_left (c' : Word N → H) : dot n (c + c') b = dot n c b + dot n c' b := by
  simp [dot, inner_add_left, Finset.sum_add_distrib]

theorem dot_smul_left (a : ℂ) : dot n (a • c) b = star a * dot n c b := by
  simp [dot, inner_smul_left, Finset.mul_sum]

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Word N → H) :
    dot n (∑ t ∈ s, f t) b = ∑ t ∈ s, dot n (f t) b := by
  simp only [dot, Finset.sum_apply, sum_inner]
  exact Finset.sum_comm

theorem norm_dot_le (n : ℕ) (c b : Word N → H) : ‖dot n c b‖ ^ 2 ≤ mass n c * mass n b := by
  calc ‖dot n c b‖ ^ 2 ≤ (∑ I ∈ words N n, ‖c I‖ * ‖b I‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => norm_inner_le_norm _ _)
    _ ≤ mass n c * mass n b := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem dot_single {x : ℕ} (hx : x ≤ n) (y T : Word N → H) :
    dot (n + 1) (single x y) T = dot n y (cap x T) := by
  induction x generalizing n y T with
  | zero =>
    simp only [dot, sum_words_succ, single_zero, cap_zero, inner_sum]
    exact Finset.sum_comm
  | succ x ih =>
    obtain ⟨n, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    refine (sum_words_succ (n + 1) _).trans (.trans ?_ (sum_words_succ n _).symm)
    exact Finset.sum_congr rfl fun a _ =>
      ih (n := n) (by omega) (fun I => y (a :: I)) fun I => T (a :: I)

theorem dot_dup {x : ℕ} (hx : x < n) (y T : Word N → H) :
    dot (n + 1) (dup x y) T = dot n y (merge x T) := by
  induction x generalizing n y T with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    simp only [dot, sum_words_succ, dup_zero, merge_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp), ite_eq_left rfl]
  | succ x ih =>
    obtain ⟨n, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    refine (sum_words_succ (n + 1) _).trans (.trans ?_ (sum_words_succ n _).symm)
    exact Finset.sum_congr rfl fun a _ =>
      ih (n := n) (by omega) (fun I => y (a :: I)) fun I => T (a :: I)

theorem dot_raise (hi : i < 2 * n + 1) (y T : Word N → H) :
    dot (n + 1) (raise i y) T = dot n y (lower i T) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using dot_single (by omega) y T
  · simpa using dot_dup (by omega) y T

theorem dot_refill (hpn : p ≤ n) (y T : Word N → H) : dot (n + 1) (refill p y) T =
    ∑ i ∈ Finset.range (2 * p + 1), (refillCoefficient N p i : ℂ) * dot n y (lower i T) := by
  rw [refill, dot_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dot_smul_left, dot_raise (by have := Finset.mem_range.1 hi; omega)]
  simp

theorem dot_refill_of_side (hN : 4 ≤ N) (hpn : p ≤ n)
    (h : ∀ i < 2 * p + 1, i ≠ p → dot n y (lower i T) = 0) :
    dot (n + 1) (refill p y) T = dot n y (lower p T) := by
  rw [dot_refill hpn, Finset.sum_eq_single p]
  · rw [refillCoefficient_self hN, Complex.ofReal_one, one_mul]
  · intro i hi hne
    rw [h i (Finset.mem_range.1 hi) hne, mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

theorem dot_lowerPart_of_side (hN : 4 ≤ N) (hpn : p ≤ n)
    (h : ∀ i < 2 * p + 1, i ≠ p → dot n (lower p T) (lower i b) = 0) :
    dot (n + 1) (lowerPart p T) b =
      (returnFactor N p : ℂ)⁻¹ * dot n (lower p T) (lower p b) := by
  rw [lowerPart, dot_smul_left, dot_refill_of_side hN hpn h]
  simp

theorem dot_eq_zero_right (h : ∀ I, I.length = n → b I = 0) : dot n c b = 0 :=
  Finset.sum_eq_zero fun I hI => by rw [h I (mem_words.1 hI), inner_zero_right]

theorem dot_lowerPart_upperPart (hN : 5 ≤ N) (hp : 1 ≤ p) (hpn : p ≤ n) (hT : IsSplit p n T) :
    dot (n + 1) (lowerPart p T) (upperPart p T) = 0 := by
  have hzero : ∀ i < 2 * p + 1, dot n (lower p T) (lower i (upperPart p T)) = 0 := fun i hi =>
    dot_eq_zero_right fun I hI => isKilled_upperPart hN hp hpn hT i hi I (by omega)
  rw [dot_lowerPart_of_side (by omega) hpn fun i hi _ => hzero i hi, hzero p (by omega), mul_zero]

theorem mass_lowerPart (hN : 5 ≤ N) (hp : 1 ≤ p) (hpn : p ≤ n) (hT : IsSplit p n T) :
    mass (n + 1) (lowerPart p T) = (returnFactor N p)⁻¹ * mass n (lower p T) := by
  have hθ : (returnFactor N p : ℂ) ≠ 0 := by exact_mod_cast (returnFactor_pos hN hp).ne'
  have hfill := fun i (hi : i < 2 * p + 1) (I : Word N) (hI : I.length = n) =>
    lower_refill (by omega) hT.middle hp hpn hi hI
  have : (mass (n + 1) (lowerPart p T) : ℂ) = (returnFactor N p : ℂ)⁻¹ * mass n (lower p T) := by
    rw [← dot_self, ← dot_self]
    conv_lhs => enter [3]; rw [lowerPart]
    have hmiddle : dot n (lower p T) (lower p (refill p (lower p T))) =
        dot n (lower p T) ((returnFactor N p : ℂ) • lower p T) :=
      dot_congr (fun _ _ => rfl) fun I hI => by
        rw [hfill p (by omega) I hI, ite_eq_left rfl, Pi.smul_apply]
    rw [dot_smul_right, lowerPart, dot_smul_left, dot_refill_of_side (by omega) hpn fun i hi hne =>
      dot_eq_zero_right fun I hI => by rw [hfill i hi I hI, ite_eq_right hne], hmiddle,
      dot_smul_right]
    simp [hθ]
  exact_mod_cast this

theorem mass_add (h : dot n c b = 0) : mass n (c + b) = mass n c + mass n b := by
  have h' : dot n b c = 0 := by rw [← star_dot, h, star_zero]
  have : (mass n (c + b) : ℂ) = mass n c + mass n b := by
    rw [← dot_self, ← dot_self, ← dot_self, dot_add_left, dot_add_right, dot_add_right, h, h']
    ring
  exact_mod_cast this

theorem mass_eq_add (hN : 5 ≤ N) (hp : 1 ≤ p) (hpn : p ≤ n) (hT : IsSplit p n T) :
    mass (n + 1) T = mass (n + 1) (lowerPart p T) + mass (n + 1) (upperPart p T) := by
  rw [← mass_add (dot_lowerPart_upperPart hN hp hpn hT), upperPart, add_sub_cancel]

end Dot

end MaxQSub.General
