import MaxQSub.General.Split

namespace MaxQSub.General

open scoped InnerProductSpace

variable {N : ℕ}

noncomputable def stepFactor (N n : ℕ) : ℝ := -(ladder N n / ladder N (n + 1))

theorem stepFactor_ne_zero (hN : 4 ≤ N) (n : ℕ) : stepFactor N n ≠ 0 :=
  neg_ne_zero.2 (div_ne_zero (ladder_ne_zero hN n) (ladder_ne_zero hN (n + 1)))

section Fill

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {q m n j : ℕ} {y T : Word N → E}

noncomputable def ladderFill (n : ℕ) (y : Word N → E) : Word N → E :=
  ∑ i ∈ Finset.range (n + 1), ((ladder N i / ladder N n : ℝ) : ℂ) • raise i y

theorem lower_fill (hN : 4 ≤ N) (hy : IsKilled (n - 1) m y) (hn : n < 2 * m + 1) (hj : j ≤ n)
    {I : Word N} (hI : I.length = m) :
    lower j (ladderFill n y) I = if j = n then ((stepFactor N n)⁻¹ : ℂ) • y I else 0 := by
  have hl := ladder_ne_zero hN n
  rw [← lowerL_apply, ladderFill, map_sum, Finset.sum_apply]
  simp only [map_smul, lowerL_apply, Pi.smul_apply]
  rw [Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.1 hi
    rw [lower_raise_of_killed hy (by omega) (by omega) (by omega) (by omega) hI]]
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← ite_zero_smul]
  congr 1
  simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_ite_eq']
  have hprev : (∑ i ∈ Finset.range (n + 1), if i + 1 = j then ((ladder N i / ladder N n : ℝ) : ℂ)
      else 0) = if j = 0 then 0 else ((ladder N (j - 1) / ladder N n : ℝ) : ℂ) := by
    obtain _ | j := j
    · simp
    · simp [Finset.sum_ite_eq', show j < n + 1 by omega]
  rw [hprev]
  have low : weight N j * ladder N j + (if j = 0 then 0 else ladder N (j - 1)) +
      ladder N (j + 1) = 0 := by
    obtain _ | j := j
    · simpa using ladder_zero (N := N)
    · simpa [add_comm (weight N (j + 1) * _)] using ladder_succ (N := N) j
  have hreal : ladder N j / ladder N n * weight N j +
      (if j = 0 then 0 else ladder N (j - 1) / ladder N n) +
        (if j + 1 ∈ Finset.range (n + 1) then ladder N (j + 1) / ladder N n else 0) =
          if j = n then (stepFactor N n)⁻¹ else 0 := by
    rcases hj.lt_or_eq with h | rfl
    · rw [ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_right h.ne]
      split_ifs at low ⊢ <;> field_simp <;> linarith
    · rw [ite_eq_right (show j + 1 ∉ Finset.range (j + 1) by simp), ite_eq_left rfl, stepFactor, inv_neg, inv_div]
      split_ifs at low ⊢ <;> field_simp <;> linarith
  have := congrArg Complex.ofReal hreal
  simp only [Complex.ofReal_add, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Complex.ofReal_inv] at this
  simpa only [Complex.ofReal_add, Complex.ofReal_mul] using this

theorem isKilled_lower (hT : IsKilled n (m + 1) T) (hn : n < 2 * m + 1) :
    IsKilled (n - 1) m (lower n T) := by
  intro i hi I hI
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  rw [lower_lower (by omega)]
  exact lower_eq_zero (m := I.length) (by omega) (fun J hJ => hT i (by omega) J (by omega)) rfl

noncomputable def peel (n : ℕ) (T : Word N → E) : Word N → E :=
  T - (stepFactor N n : ℂ) • ladderFill n (lower n T)

theorem isKilled_peel (hN : 4 ≤ N) (hT : IsKilled n (m + 1) T) (hn : n < 2 * m + 1) :
    IsKilled (n + 1) (m + 1) (peel n T) := by
  intro i hi I hI
  have hc : (stepFactor N n : ℂ) ≠ 0 := by exact_mod_cast stepFactor_ne_zero hN n
  rw [← lowerL_apply, peel, map_sub, map_smul, lowerL_apply, lowerL_apply, Pi.sub_apply,
    Pi.smul_apply, lower_fill hN (isKilled_lower hT hn) hn (by omega) (by omega)]
  split_ifs with h
  · rw [h, smul_inv_smul₀ hc, sub_self]
  · rw [hT i (by omega) I hI, smul_zero, sub_zero]

noncomputable def strip : ℕ → (Word N → E) → Word N → E
  | 0, b => b
  | n + 1, b => peel n (strip n b)

theorem isKilled_strip (hN : 4 ≤ N) {s : ℕ} (b : Word N → E) (hn : n ≤ 2 * s - 1) :
    IsKilled n s (strip n b) := by
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    obtain ⟨s, rfl⟩ : ∃ l, s = l + 1 := ⟨s - 1, by omega⟩
    exact isKilled_peel hN (ih (by omega)) (by omega)

end Fill

section Dot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q m n s : ℕ}
  {y T c b : Word N → H}

theorem dot_raise_right {i : ℕ} (hi : i < 2 * m + 1) (T y : Word N → H) :
    dot (m + 1) T (raise i y) = dot m (lower i T) y := by
  rw [← star_dot, dot_raise hi, star_dot]

theorem dot_fill (hn : n < 2 * m + 1) (y T : Word N → H) : dot (m + 1) (ladderFill n y) T =
    ∑ i ∈ Finset.range (n + 1), ((ladder N i / ladder N n : ℝ) : ℂ) * dot m y (lower i T) := by
  rw [ladderFill, dot_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dot_smul_left, dot_raise (by have := Finset.mem_range.1 hi; omega)]
  simp

theorem dot_fill_of_killed (hN : 4 ≤ N) (hn : n < 2 * m + 1) (hT : IsKilled n (m + 1) T)
    (y : Word N → H) : dot (m + 1) (ladderFill n y) T = dot m y (lower n T) := by
  rw [dot_fill hn, Finset.sum_eq_single n]
  · rw [div_self (ladder_ne_zero hN n), Complex.ofReal_one, one_mul]
  · intro i hi hne
    have := Finset.mem_range.1 hi
    rw [dot_eq_zero_right fun I hI => hT i (by omega) I (by omega), mul_zero]
  · simp

theorem dot_fill_eq_zero (hn : n < 2 * m + 1) (hc : IsKilled (n + 1) (m + 1) c) (y : Word N → H) :
    dot (m + 1) c (ladderFill n y) = 0 := by
  rw [← star_dot, dot_fill hn, Finset.sum_eq_zero, star_zero]
  intro i hi
  rw [dot_eq_zero_right fun I hI => hc i (Finset.mem_range.1 hi) I (by omega), mul_zero]

theorem dot_peel (hn : n < 2 * m + 1) (hc : IsKilled (n + 1) (m + 1) c) (T : Word N → H) :
    dot (m + 1) c (peel n T) = dot (m + 1) c T := by
  rw [peel, dot_sub_right, dot_smul_right, dot_fill_eq_zero hn hc, mul_zero, sub_zero]

theorem mass_peel (hN : 4 ≤ N) (hT : IsKilled n (m + 1) T) (hn : n < 2 * m + 1) :
    mass (m + 1) (peel n T) = mass (m + 1) T - stepFactor N n * mass m (lower n T) := by
  have : (mass (m + 1) (peel n T) : ℂ) =
      mass (m + 1) T - stepFactor N n * mass m (lower n T) := by
    rw [← dot_self, dot_peel hn (isKilled_peel hN hT hn), ← dot_self, ← dot_self]
    conv_lhs => rw [← star_dot, peel, dot_sub_right, dot_smul_right, star_sub, star_dot, star_mul',
      star_dot, dot_fill_of_killed hN hn hT]
    simp
  exact_mod_cast this

theorem dot_strip (hc : IsKilled n s c) (hn : n ≤ 2 * s - 1) (b : Word N → H) :
    dot s c (strip n b) = dot s c b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨s, rfl⟩ : ∃ l, s = l + 1 := ⟨s - 1, by omega⟩
    rw [strip, dot_peel (by omega) hc, ih (fun i hi => hc i (by omega)) (by omega)]

theorem eq_smul_of_dot (hc : IsKilled q s c) (hb : IsKilled q s b) {β : ℂ}
    (h : ∀ y : Word N → H, IsKilled q s y → dot s y c = β * dot s y b) {I : Word N}
    (hI : I.length = s) : c I = β • b I := by
  have hkilled : IsKilled q s (c - β • b) := fun i hi I hI => by
    rw [← lowerL_apply, map_sub, map_smul, lowerL_apply, lowerL_apply, Pi.sub_apply, Pi.smul_apply,
      hc i hi I hI, hb i hi I hI, smul_zero, sub_zero]
  have hzero : dot s (c - β • b) (c - β • b) = 0 := by
    rw [dot_sub_right, dot_smul_right, h _ hkilled, sub_self]
  rw [dot_self] at hzero
  have hmass : mass s (c - β • b) = 0 := by exact_mod_cast hzero
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 hmass I (mem_words.2 hI)
  exact sub_eq_zero.1 (by simpa using this)

end Dot

end MaxQSub.General
