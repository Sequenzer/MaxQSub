import MaxQSub.General.Glue
import MaxQSub.Positivity

namespace MaxQSub.General

variable {N : ℕ}

theorem eq_onPattern {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N)
    {I : Word N} (hI : I.length = k) (hk : k ≤ 6) : v I = onPattern hN v (I.map I.idxOf) := by
  have hidx : ∀ a : {a // a ∈ I}, I.idxOf a.1 < 6 := fun a =>
    (List.idxOf_lt_length_of_mem a.2).trans_le (hI.trans_le hk)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : {a // a ∈ I} => a.1) (fun a => label hN (I.idxOf a.1)) Subtype.val_injective
    (fun a b h => Subtype.ext ((List.idxOf_inj a.2).1 ((label_inj hN (hidx a) (hidx b)).1 h)))
  rw [onPattern, ← hv σ I hI, List.map_map]
  exact congrArg v (List.map_congr_left fun a ha => hσ ⟨a, ha⟩)

def crossingVector : Word N → ℂ
  | [i, j, k, l] => if i = k ∧ j = l then 1 else 0
  | _ => 0

theorem IsCyclicallyHighest.four_values {w : Word N → ℂ} (hw : IsCyclicallyHighest 4 w)
    (hN : 6 ≤ N) (i j k l : Fin N) (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hli : l ≠ i) :
    (N - 2) * (N - 3) * w [i, j, k, l] = onPattern hN w [0, 1, 0, 1] *
      (if i = k then if j = l then (N - 2) * (N - 3) else -(N - 3)
        else if j = l then -(N - 3) else 1 : ℂ) := by
  have h₁ := onPattern_fresh hw.map_perm hN [0, 1, 0] [] [1, 0] 3 (by decide) (hw.cap_at rfl)
  have h₂ := onPattern_fresh hw.map_perm hN [0, 1] [1] [0, 1] 2 (by decide) (hw.cap_at rfl)
  have h₃ := onPattern_fresh hw.map_perm hN [0, 1, 2] [] [0, 1, 2] 3 (by decide) (hw.cap_at rfl)
  have h₄ := hw.eq_zero_of_not_reduced hN (p := [0, 1, 0, 0]) rfl (by norm_num) (by decide)
  have h₅ := hw.eq_zero_of_not_reduced hN (p := [0, 1, 1, 1]) rfl (by norm_num) (by decide)
  have h₆ := hw.eq_zero_of_not_reduced hN (p := [0, 1, 2, 0]) rfl (by norm_num) (by decide)
  have h₇ := hw.eq_zero_of_not_reduced hN (p := [0, 1, 2, 2]) rfl (by norm_num) (by decide)
  rw [eq_onPattern hw.map_perm hN rfl (by norm_num)]
  change onPattern hN w _ = 0 at h₄ h₅ h₆ h₇
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, h₄, h₅, h₆, h₇] at h₁ h₂ h₃
  push_cast at h₁ h₂ h₃
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik hjl
    simp [List.idxOf_cons, hij]
    ring
  · subst hik
    simp [List.idxOf_cons, hij, hjl, Ne.symm hli]
    linear_combination (N - 3) * h₁
  · subst hjl
    simp [List.idxOf_cons, hij, hik, hjk]
    linear_combination (N - 3) * h₂
  · simp [List.idxOf_cons, hij, hjk, hkl, hik, hjl, Ne.symm hli]
    linear_combination (N - 2) * h₃ - h₂

theorem IsCyclicallyHighest.crossingVector_sub {w : Word N → ℂ} (hw : IsCyclicallyHighest 4 w)
    (hN : 6 ≤ N) : IsNoncrossing 4 (((N - 2) * (N - 3) : ℂ) • w -
      (onPattern hN w [0, 1, 0, 1] * (N ^ 2 - 3 * N + 1)) • crossingVector) := by
  have one : IsNoncrossing (N := N) 1 (single 0 fun _ => 1) := .single le_rfl .unit
  have two := one.single (x := 0) (by norm_num)
  have three := two.single (x := 0) (by norm_num)
  have pair := one.dup (x := 0) (by norm_num)
  have gap := pair.single (x := 1) (by norm_num)
  set c := onPattern hN w [0, 1, 0, 1]
  have all := three.single (x := 0) (by norm_num)
  have skew₁ := (two.dup (x := 0) (by norm_num)).single (x := 1) (by norm_num)
  have skew₂ := gap.single (x := 0) (by norm_num)
  have adjacent₁ := three.dup (x := 0) (by norm_num)
  have adjacent₂ := three.dup (x := 1) (by norm_num)
  have adjacent₃ := three.dup (x := 2) (by norm_num)
  have adjacent₄ := gap.single (x := 1) (by norm_num)
  have pairs₁ := (pair.single (x := 0) (by norm_num)).dup (x := 0) (by norm_num)
  have pairs₂ := gap.dup (x := 1) (by norm_num)
  have triple₁ := (two.dup (x := 0) (by norm_num)).dup (x := 0) (by norm_num)
  have triple₂ := (two.dup (x := 1) (by norm_num)).dup (x := 1) (by norm_num)
  have triple₃ := gap.dup (x := 2) (by norm_num)
  have triple₄ := gap.dup (x := 0) (by norm_num)
  have equal := (pair.dup (x := 0) (by norm_num)).dup (x := 0) (by norm_num)
  refine (((((all.smul c).add ((skew₁.add skew₂).smul (-(N - 2) * c))).add
    ((((adjacent₁.add adjacent₂).add adjacent₃).add adjacent₄).smul (-c))).add
    ((pairs₁.add pairs₂).smul c)).add
    ((((triple₁.add triple₂).add triple₃).add triple₄).smul ((N - 1) * c))).add
    (equal.smul (-(N * (N - 1)) * c)) |>.congr fun I hI => ?_
  obtain ⟨i, j, k, l, rfl⟩ := List.length_eq_four.1 hI
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, crossingVector, single_zero,
    single_cons, dup_zero, dup_cons]
  by_cases hij : i = j
  · subst hij
    have h₀ : w [i, i, k, l] = 0 := hw.merge_at (I := []) rfl
    rw [h₀]
    by_cases hik : i = k <;> by_cases hkl : k = l <;> by_cases hil : i = l <;> simp_all <;> ring
  by_cases hjk : j = k
  · subst hjk
    have h₀ : w [i, j, j, l] = 0 := hw.merge_at (I := [i]) rfl
    rw [h₀]
    by_cases hjl : j = l <;> by_cases hil : i = l <;> simp_all <;> ring
  by_cases hkl : k = l
  · subst hkl
    have h₀ : w [i, j, k, k] = 0 := hw.merge_at (I := [i, j]) (J := []) rfl
    rw [h₀]
    by_cases hik : i = k <;> simp_all
    ring
  by_cases hli : l = i
  · subst hli
    have h₀ : w [l, j, k, l] = 0 := hw.ends_eq (I := [j, k]) rfl
    rw [h₀]
    simp_all [eq_comm]
  rw [hw.four_values hN i j k l hij hjk hkl hli]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp_all [eq_comm] <;> ring

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A}

theorem isClassical_of_crossingVector (h : M.IsFixed 4 crossingVector) : M.IsClassical := by
  intro i a j b
  have hword : ∀ i j, ∑ a, ∑ b, M.u i a * (M.u j b * (M.u i a * M.u j b)) = 1 := fun i j => by
    simpa [sum_words_succ, sum_words_zero, coeff, crossingVector, ite_and] using h [i, j, i, j] rfl
  have hsandwich : ∀ i j, ∑ a, ∑ b, M.u i a * (M.u j b * M.u i a) = 1 := fun i j => by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, M.row, one_mul, M.idem]
  have hzero : ∑ a, ∑ b, star (M.u i a * M.u j b - M.u j b * M.u i a) *
      (M.u i a * M.u j b - M.u j b * M.u i a) = 0 := by
    have hexpand : ∀ a b, star (M.u i a * M.u j b - M.u j b * M.u i a) *
        (M.u i a * M.u j b - M.u j b * M.u i a) =
        M.u j b * (M.u i a * M.u j b) - M.u j b * (M.u i a * (M.u j b * M.u i a)) -
          M.u i a * (M.u j b * (M.u i a * M.u j b)) + M.u i a * (M.u j b * M.u i a) := fun a b => by
      have ha : ∀ x, M.u i a * (M.u i a * x) = M.u i a * x := fun x => by rw [← mul_assoc, M.idem]
      have hb : ∀ x, M.u j b * (M.u j b * x) = M.u j b * x := fun x => by rw [← mul_assoc, M.idem]
      simp only [star_sub, star_mul, M.star_u, sub_mul, mul_sub, mul_assoc, ha, hb]
      abel
    simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hword, hsandwich]
    rw [Finset.sum_comm, hsandwich j i, Finset.sum_comm, hword j i]
    simp
  exact sub_eq_zero.1 (sum_sum_star_mul_self_eq_zero _ hzero a b)

theorem isClassical_of_four (hN : 6 ≤ N) {w : Word N → ℂ} (hfix : M.IsFixed 4 w)
    (hw : IsCyclicallyHighest 4 w) (hne : onPattern hN w [0, 1, 0, 1] ≠ 0) : M.IsClassical := by
  have he : (N : ℂ) ^ 2 - 3 * N + 1 ≠ 0 := by
    have : (N : ℤ) ^ 2 - 3 * N + 1 ≠ 0 := by nlinarith
    exact_mod_cast this
  have h := (hfix.smul ((N - 2) * (N - 3) : ℂ)).sub ((hw.crossingVector_sub hN).isFixed M)
  rw [sub_sub_cancel] at h
  exact isClassical_of_crossingVector ((h.smul
    (onPattern hN w [0, 1, 0, 1] * (N ^ 2 - 3 * N + 1) : ℂ)⁻¹).congr fun I _ => by
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hne he), one_smul])

end MagicUnitary

theorem isUnit_of_sq_eq_mul {m B D : ℤ} (h : B ^ 2 = m * D) (hB : m ∣ B ^ 2 - 1) : IsUnit m :=
  isUnit_of_dvd_one ((dvd_sub_right (Dvd.intro _ h.symm)).1 hB)

theorem eq_zero_of_first_line {N : ℕ} (hN : 6 ≤ N) {b c : ℂ}
    (hg : (14 - 3 * N) * b ^ 2 + 2 * (N ^ 2 - 10 * N + 26) * b * c
      + (2 * N ^ 2 - 20 * N + 49) * c ^ 2 = 0)
    (hk : (N - 4) * b ^ 2 = (2 * N - 9) * c ^ 2) : b = 0 ∧ c = 0 := by
  have hlead : (14 - 3 * N : ℂ) ≠ 0 := by
    have : (14 - 3 * N : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  by_cases hc : c = 0
  · subst hc
    exact ⟨by simpa [hlead] using hg, rfl⟩
  exfalso
  have hlin : (N - 4) * (N ^ 2 - 10 * N + 26) * b
      = -(((N - 4) * (N - 5) * (N - 8) - 1) * c) := by
    refine mul_left_cancel₀ hc ?_
    linear_combination (N - 4) / 2 * hg - (14 - 3 * N) / 2 * hk
  have hsq : ((N - 4) * (N - 5) * (N - 8) - 1 : ℂ) ^ 2
      = (N - 4) * ((2 * N - 9) * (N ^ 2 - 10 * N + 26) ^ 2) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hc) ?_
    linear_combination (N - 4) * (N ^ 2 - 10 * N + 26) ^ 2 * hk
      - ((N - 4) * (N ^ 2 - 10 * N + 26) * b - ((N - 4) * (N - 5) * (N - 8) - 1) * c) * hlin
  have hint : (((N : ℤ) - 4) * (N - 5) * (N - 8) - 1) ^ 2
      = (N - 4) * ((2 * N - 9) * (N ^ 2 - 10 * N + 26) ^ 2) := by exact_mod_cast hsq
  have := Int.isUnit_iff.1 (isUnit_of_sq_eq_mul hint
    ⟨((N - 5) * (N - 8)) * (((N : ℤ) - 4) * (N - 5) * (N - 8) - 2), by ring⟩)
  omega

theorem eq_zero_of_second_line {N : ℕ} (hN : 6 ≤ N) {v c : ℂ}
    (hg : (5 * N - 2) * v ^ 2 - 2 * N * (N - 5) * v * c - 3 * (N - 5) * c ^ 2 = 0)
    (hk : (N ^ 2 - 4 * N + 2) * v ^ 2 = (N - 5) * (N - 2) * c ^ 2) : v = 0 ∧ c = 0 := by
  have hlead : (5 * N - 2 : ℂ) ≠ 0 := by
    have : (5 * N - 2 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hfive : (N - 5 : ℂ) ≠ 0 := by
    have : (N - 5 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  by_cases hc : c = 0
  · subst hc
    exact ⟨by simpa [hlead] using hg, rfl⟩
  exfalso
  have hlin : N * (N ^ 2 - 4 * N + 2) * v = (N ^ 2 - 1) * c := by
    refine mul_left_cancel₀ (mul_ne_zero hfive hc) ?_
    linear_combination (5 * N - 2) / 2 * hk - (N ^ 2 - 4 * N + 2) / 2 * hg
  have hsq : ((N ^ 2 - 1 : ℂ)) ^ 2 = N * (N * (N ^ 2 - 4 * N + 2) * ((N - 5) * (N - 2))) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hc) ?_
    linear_combination N ^ 2 * (N ^ 2 - 4 * N + 2) * hk
      - (N * (N ^ 2 - 4 * N + 2) * v + (N ^ 2 - 1) * c) * hlin
  have hint : ((N : ℤ) ^ 2 - 1) ^ 2
      = N * (N * (N ^ 2 - 4 * N + 2) * ((N - 5) * (N - 2))) := by exact_mod_cast hsq
  have := Int.isUnit_iff.1 (isUnit_of_sq_eq_mul hint ⟨(N : ℤ) * (N ^ 2 - 2), by ring⟩)
  omega

theorem eq_zero_of_three_quadratics {N : ℕ} (hN : 6 ≤ N) {a b c : ℂ}
    (hg : a ^ 2 - 2 * (N - 2) * a * b + 4 * a * c + (N + 2) * b ^ 2 - 4 * (N - 3) * b * c
      + (N ^ 2 - 8 * N + 17) * c ^ 2 = 0)
    (hh : (2 * N - 5) * a ^ 2 - 2 * (N ^ 2 - 4 * N + 6) * a * b + 2 * (N + 1) * a * c
      + (5 * N - 4) * b ^ 2 - 4 * (2 * N - 5) * b * c + (N ^ 2 - 8 * N + 19) * c ^ 2 = 0)
    (hk : 2 * a ^ 2 - 2 * (N - 4) * a * b - 2 * a * c + (N ^ 2 - 8 * N + 10) * b ^ 2
      + 4 * (N - 2) * b * c - (N - 4) * (2 * N - 5) * c ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have htwo : (N - 2 : ℂ) ≠ 0 := by
    have : (N - 2 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hfive : (N - 5 : ℂ) ≠ 0 := by
    have : (N - 5 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  have hprod : (a - 2 * b + (N - 4) * c) * (a + 2 * b - (N - 2) * c) = 0 := by
    refine mul_left_cancel₀ htwo ?_
    linear_combination hh + hk - (N - 1) * hg
  rcases mul_eq_zero.1 hprod with h | h
  · obtain rfl : a = 2 * b - (N - 4) * c := by linear_combination h
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ c = 0 := eq_zero_of_first_line hN (by linear_combination hg) (by
      refine mul_left_cancel₀ hfive ?_
      linear_combination hk - hg)
    simp
  · obtain rfl : a = (N - 2) * c - 2 * b := by linear_combination h
    obtain ⟨hv, rfl⟩ : b - c = 0 ∧ c = 0 := eq_zero_of_second_line hN
      (by linear_combination hg) (by linear_combination hk)
    obtain rfl : b = 0 := by simpa using hv
    simp

theorem eq_zero_of_glue_relations (hN : 6 ≤ N) {X Y Z s t r q z₁ z₂ : ℂ}
    (hs : commonDenominator N * s = N * (N ^ 4 - 12 * N ^ 3 + 50 * N ^ 2 - 85 * N + 50) * X ^ 2 +
      (N ^ 4 - 12 * N ^ 3 + 50 * N ^ 2 - 85 * N + 50) * Z ^ 2 -
      (2 * N ^ 3 - 18 * N ^ 2 + 48 * N - 40) * X * Z)
    (ht : commonDenominator N * t = (2 * N ^ 3 - 14 * N ^ 2 + 24 * N - 4) * X ^ 2 +
      (N ^ 3 - 9 * N ^ 2 + 23 * N - 14) * Y ^ 2 + (2 * N ^ 3 - 17 * N ^ 2 + 39 * N - 11) * Z ^ 2 -
      8 * X * Y - (4 * N ^ 2 - 16 * N + 4) * X * Z + (6 * N - 24) * Y * Z)
    (hr : commonDenominator N * r = (N ^ 2 - N - 4) * X ^ 2 + (N - 4) * Y ^ 2 +
      (7 * N - 26) * Z ^ 2 - (2 * N ^ 2 - 10 * N + 8) * X * Y -
      (4 * N ^ 2 - 20 * N + 24) * X * Z + (2 * N ^ 3 - 18 * N ^ 2 + 46 * N - 24) * Y * Z)
    (hq : commonDenominator N * q = (N ^ 2 - N - 4) * X ^ 2 + (N - 4) * Y ^ 2 +
      (7 * N - 26) * Z ^ 2 - (2 * N ^ 2 - 10 * N + 8) * X * Y -
      (4 * N ^ 2 - 20 * N + 24) * X * Z + (2 * N ^ 3 - 18 * N ^ 2 + 46 * N - 24) * Y * Z)
    (hz₁ : commonDenominator N * z₁ = -(N ^ 4 - 10 * N ^ 3 + 30 * N ^ 2 - 25 * N) * X ^ 2 +
      (N ^ 4 - 13 * N ^ 3 + 58 * N ^ 2 - 99 * N + 45) * Z ^ 2 + (2 * N ^ 2 - 14 * N + 20) * X * Z)
    (hz₂ : commonDenominator N * z₂ = (N ^ 2 - N - 4) * X ^ 2 + Y ^ 2 +
      (N ^ 3 - 9 * N ^ 2 + 26 * N - 21) * Z ^ 2 - (2 * N ^ 2 - 10 * N + 8) * X * Y -
      (4 * N ^ 2 - 20 * N + 24) * X * Z + (4 * N - 14) * Y * Z)
    (hmerge : (N - 1) * (N - 3) * s = (N - 2) ^ 2 * t)
    (hcap : (N - 2) * (N ^ 2 - 3 * N + 1) * r + s + (N - 2) * t = 0)
    (hrot : (N - 3) * s + (N - 2) * q = (N - 2) * (N ^ 2 - 5 * N + 5) * (z₁ - z₂)) :
    X = 0 ∧ Y = 0 ∧ Z = 0 := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  have he : (N : ℂ) ^ 2 - 3 * N + 1 ≠ 0 := by
    have : (N : ℤ) ^ 2 - 3 * N + 1 ≠ 0 := by nlinarith
    exact_mod_cast this
  have hf : (N : ℂ) ^ 2 - 5 * N + 5 ≠ 0 := by
    have : (N : ℤ) ^ 2 - 5 * N + 5 ≠ 0 := by nlinarith
    exact_mod_cast this
  obtain ⟨ha, hb, hc⟩ := eq_zero_of_three_quadratics hN
    (a := 4 * X - (N ^ 2 - 7 * N + 11) * Y - (2 * N - 7) * Z)
    (b := 2 * (N - 3) * X - (N - 4) * Y - (N ^ 2 - 7 * N + 13) * Z)
    (c := (N - 1) * (N - 4) * X - Y - (2 * N - 7) * Z)
    (by
      refine mul_left_cancel₀ (mul_ne_zero he h₂) ?_
      linear_combination (N - 5) * commonDenominator N * ((N - 2) * hmerge - (N - 3) * hcap) -
        (N - 5) * ((N - 2) * ((N - 1) * (N - 3) * hs - (N - 2) ^ 2 * ht) -
          (N - 3) * ((N - 2) * (N ^ 2 - 3 * N + 1) * hr + hs + (N - 2) * ht)))
    (by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he hf) h₂) ?_
      linear_combination (N - 5) * commonDenominator N * (N * (N ^ 2 - 5 * N + 5) * hmerge +
          (-N ^ 4 + 9 * N ^ 3 - 27 * N ^ 2 + 30 * N - 10) * hcap) -
        (N - 5) * (N * (N ^ 2 - 5 * N + 5) * ((N - 1) * (N - 3) * hs - (N - 2) ^ 2 * ht) +
          (-N ^ 4 + 9 * N ^ 3 - 27 * N ^ 2 + 30 * N - 10) *
            ((N - 2) * (N ^ 2 - 3 * N + 1) * hr + hs + (N - 2) * ht)))
    (by
      refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero he hf) h₂) ?_
      linear_combination (N - 5) * commonDenominator N *
          ((-N ^ 3 + 6 * N ^ 2 - 10 * N + 6) * hmerge + (-N ^ 2 + 6 * N - 7) * hcap -
            (N - 2) * (N ^ 2 - 3 * N + 1) * hrot) -
        (N - 5) * ((-N ^ 3 + 6 * N ^ 2 - 10 * N + 6) *
            ((N - 1) * (N - 3) * hs - (N - 2) ^ 2 * ht) +
          (-N ^ 2 + 6 * N - 7) * ((N - 2) * (N ^ 2 - 3 * N + 1) * hr + hs + (N - 2) * ht) -
          (N - 2) * (N ^ 2 - 3 * N + 1) * ((N - 3) * hs + (N - 2) * hq -
            (N - 2) * (N ^ 2 - 5 * N + 5) * (hz₁ - hz₂))))
  have hXY : N * X + (N - 2) * Y = 0 := by
    refine mul_left_cancel₀ h₅ ?_
    linear_combination hc - ha
  have hX : X = 0 := by
    have hdet : ((N ^ 2 - 7 * N + 13) * ((N - 1) * (N - 2) * (N - 4) + N) -
        (2 * N - 7) * (3 * N ^ 2 - 14 * N + 12) : ℂ) ≠ 0 := by
      have : ((N : ℤ) ^ 2 - 7 * N + 13) * ((N - 1) * (N - 2) * (N - 4) + N) -
          (2 * N - 7) * (3 * N ^ 2 - 14 * N + 12) ≠ 0 := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
        push_cast
        ring_nf
        positivity
      exact_mod_cast this
    refine (mul_eq_zero.1 ?_).resolve_left hdet
    linear_combination (N ^ 2 - 7 * N + 13) * ((N - 2) * hc + hXY) -
      (2 * N - 7) * ((N - 2) * hb + (N - 4) * hXY)
  have hY : Y = 0 := (mul_eq_zero.1 (by linear_combination hXY - N * hX)).resolve_left h₂
  have hZ : (2 * N - 7 : ℂ) ≠ 0 := by
    have : (2 * N - 7 : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  exact ⟨hX, hY, (mul_eq_zero.1 (by
    linear_combination (N - 1) * (N - 4) * hX - hY - hc)).resolve_left hZ⟩

theorem normSq_combination_eq_zero {P Q : ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : α * ((2 * P + Q) * star (2 * P + Q)) + β * (Q * star Q) = 0) : P = 0 ∧ Q = 0 := by
  have hreal : α * Complex.normSq (2 * P + Q) + β * Complex.normSq Q = 0 := by
    simp only [Complex.star_def, Complex.mul_conj] at h
    exact_mod_cast h
  have h₁ := Complex.normSq_nonneg (2 * P + Q)
  have h₂ := Complex.normSq_nonneg Q
  have hQ : Q = 0 := Complex.normSq_eq_zero.1 (by nlinarith [mul_nonneg hα.le h₁])
  subst hQ
  have hP : 2 * P + 0 = 0 := Complex.normSq_eq_zero.1 (by
    simp only [map_zero, mul_zero, add_zero] at hreal
    simpa using (mul_eq_zero.1 hreal).resolve_left hα.ne')
  exact ⟨by simpa using hP, rfl⟩

theorem basicValues_eq (hN : 6 ≤ N) (w : Word N → ℂ) : basicValues hN w =
    ![onPattern hN w [0, 1, 0, 1, 0, 1], (N - 2) * onPattern hN w [0, 1, 2, 0, 1, 2],
      (N - 2) * onPattern hN w [0, 1, 0, 2, 1, 2], (N - 2) * onPattern hN w [0, 1, 2, 0, 2, 1],
      (N - 2) * onPattern hN w [0, 1, 2, 1, 0, 2]] := rfl

theorem IsCyclicallyHighest.eq_zero_of_basicValues {w : Word N → ℂ}
    (hw : IsCyclicallyHighest 6 w) (hN : 6 ≤ N) (h : basicValues hN w = 0) {I : Word N}
    (hI : I.length = 6) : w I = 0 := by
  refine hw.eq_zero hN (by norm_num) le_rfl (fun p hp hlt _ _ => ?_) hI
  have hcard : p.toFinset.card ≤ 6 := p.toFinset_card_le.trans_eq hp
  have hvalue := hw.value hN hp hlt hcard
  rw [h] at hvalue
  exact (mul_eq_zero.1 (hvalue.trans (by simp [combine]))).resolve_left (scale_ne_zero hN hcard)

theorem onPattern_glue (hN : 6 ≤ N) (w w' : Word N → ℂ) (p q : Pattern) (hp : p.length = 3) :
    onPattern hN (glue w w') (p ++ q) =
      gram w (fun J => w' J.reverse) (p.map (label hN)) (q.reverse.map (label hN)) := by
  have hlen : (p.map (label hN)).length = 3 := by simpa using hp
  rw [onPattern, glue, List.map_append, List.take_left' hlen, List.drop_left' hlen,
    List.map_reverse]

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {w : Word N → ℂ}

theorem rotate_eq (hN : 6 ≤ N) (hfix : M.IsFixed 6 w) (hw : IsCyclicallyHighest 6 w)
    (hlow : ∀ j < 6, ∀ y, M.IsFixed j y → IsNoncrossing j y) {I : Word N} (hI : I.length = 6) :
    rotate w I = w I := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  set u := w - rotate w with hu
  have hufix : M.IsFixed 6 u := hfix.sub hfix.rotate
  have huw : IsCyclicallyHighest 6 u := hw.sub (hw.rotate (by norm_num)) (by norm_num)
  have hstar := huw.star_comp (by norm_num)
  have hconj : IsCyclicallyHighest 6 (conjReverse u) := hstar.reverse_comp (by norm_num)
  have hglue := huw.glue hconj
  have hrel := hglue.outer_cap_relation hN (hlow 4 (by norm_num) _
    (((hufix.glue hufix.conjReverse).rotate.merge (by norm_num)).cap (by norm_num)))
  have hback : (fun J : Word N => conjReverse u J.reverse) = fun J => star (u J) := by
    funext J
    simp [conjReverse]
  set P := (N - 2 : ℂ) * onPattern hN u [0, 1, 0, 2, 1, 2] with hP
  set Q := (N - 2 : ℂ) * onPattern hN u [0, 1, 2, 0, 2, 1] with hQ
  have hrot : ∀ p : Pattern, onPattern hN u p = onPattern hN w p - onPattern hN w (p.rotate 1) :=
    fun p => by simp [hu, onPattern, rotate, List.map_rotate]
  have hwp := onPattern_congr hw.map_perm hN le_rfl
  have hx : onPattern hN u [0, 1, 0, 1, 0, 1] = 0 := by
    rw [hrot, sub_eq_zero]
    exact hwp _ _ (by decide)
  have hy : onPattern hN u [0, 1, 2, 0, 1, 2] = 0 := by
    rw [hrot, sub_eq_zero]
    exact hwp _ _ (by decide)
  have hz : (N - 2 : ℂ) * onPattern hN u [0, 1, 2, 1, 0, 2] = -(P + Q) := by
    rw [hP, hQ, hrot, hrot, hrot, hwp ([0, 1, 0, 2, 1, 2].rotate 1) [0, 1, 2, 0, 2, 1] (by decide),
      hwp ([0, 1, 2, 0, 2, 1].rotate 1) [0, 1, 2, 1, 0, 2] (by decide),
      hwp ([0, 1, 2, 1, 0, 2].rotate 1) [0, 1, 0, 2, 1, 2] (by decide)]
    ring
  have hbasic : basicValues hN u = ![0, 0, P, Q, -(P + Q)] := by
    rw [basicValues_eq, hx, hy, hz, mul_zero]
  have hbasic' : basicValues hN (fun J => star (u J)) =
      ![0, 0, star P, star Q, -(star P + star Q)] := by
    have hcomp : ∀ p, onPattern hN (fun J => star (u J)) p = star (onPattern hN u p) :=
      fun _ => rfl
    have hreal : star (N - 2 : ℂ) = N - 2 := by simp
    have hz' := congrArg star hz
    rw [star_mul', hreal, star_neg, star_add] at hz'
    rw [basicValues_eq, hcomp, hcomp, hcomp, hcomp, hcomp, hx, hy, hz', hP, hQ, star_mul',
      star_mul', hreal, star_zero, mul_zero]
  have hs := gram_eq_table huw hstar hN (by decide) tableRepeated_isTableOf
  have ht := gram_eq_table huw hstar hN (by decide) tableDistinct_isTableOf
  have hq := gram_eq_table huw hstar hN (by decide) tableRightSwap_isTableOf
  rw [hbasic, hbasic'] at hs ht hq
  have es := onPattern_glue hN u (conjReverse u) [0, 1, 0] [0, 1, 0] rfl
  have et := onPattern_glue hN u (conjReverse u) [0, 1, 2] [2, 1, 0] rfl
  have eq := onPattern_glue hN u (conjReverse u) [0, 1, 2] [1, 2, 0] rfl
  rw [hback] at es et eq
  rw [show [0, 1, 0, 0, 1, 0] = [0, 1, 0] ++ [0, 1, 0] from rfl, es,
    show [0, 1, 2, 2, 1, 0] = [0, 1, 2] ++ [2, 1, 0] from rfl, et,
    show [0, 1, 2, 1, 2, 0] = [0, 1, 2] ++ [1, 2, 0] from rfl, eq] at hrel
  have hvs := tableRepeated_value_of_sum_zero hN P Q (star P) (star Q)
  have hvt := tableDistinct_value_of_sum_zero hN P Q (star P) (star Q)
  have hvq := tableRightSwap_value_of_sum_zero hN P Q (star P) (star Q)
  rw [← hs] at hvs
  rw [← ht] at hvt
  rw [← hq] at hvq
  have hN' : (6 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hP₀, hQ₀⟩ := normSq_combination_eq_zero (P := P) (Q := Q)
    (α := 2 * N ^ 2 - 7 * N + 4) (β := 2 * N ^ 2 - 9 * N + 8) (by nlinarith) (by nlinarith) (by
      refine mul_left_cancel₀ (mul_ne_zero h₂ h₅) ?_
      push_cast
      simp only [star_add, star_mul', star_ofNat, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append] at hrel hvs hvt hvq ⊢
      linear_combination 2 * commonDenominator N * hrel - 2 * hvs - 2 * (N - 2) * hvt -
        2 * (N - 2) * (N ^ 2 - 3 * N + 1) * hvq)
  have hzero := huw.eq_zero_of_basicValues hN (by
    rw [hbasic, hP₀, hQ₀]
    ext i
    fin_cases i <;> simp) hI
  exact (sub_eq_zero.1 hzero).symm

theorem eq_zero_of_six (hN : 6 ≤ N) (hS : M.ContainsSym) (hfix : M.IsFixed 6 w)
    (hw : IsCyclicallyHighest 6 w) (hlow : ∀ j < 6, ∀ y, M.IsFixed j y → IsNoncrossing j y)
    {I : Word N} (hI : I.length = 6) : w I = 0 := by
  have hrot : ∀ p : Pattern, p.length = 6 → onPattern hN w (p.rotate 1) = onPattern hN w p :=
    fun p hp => by
      rw [onPattern, List.map_rotate]
      exact rotate_eq hN hfix hw hlow (by simpa using hp)
  have hwp := onPattern_congr hw.map_perm hN le_rfl
  have hz₁ : onPattern hN w [0, 1, 2, 0, 2, 1] = onPattern hN w [0, 1, 0, 2, 1, 2] := by
    rw [← hrot [0, 1, 0, 2, 1, 2] rfl]
    exact hwp _ _ (by decide)
  have hz₂ : onPattern hN w [0, 1, 2, 1, 0, 2] = onPattern hN w [0, 1, 0, 2, 1, 2] := by
    rw [← hz₁, ← hrot [0, 1, 2, 0, 2, 1] rfl]
    exact hwp _ _ (by decide)
  have hrev := hw.reverse_comp (by norm_num)
  have hcomp : ∀ p, onPattern hN (fun J => w J.reverse) p = onPattern hN w p.reverse := fun p => by
    rw [onPattern, onPattern, List.map_reverse]
  set X := onPattern hN w [0, 1, 0, 1, 0, 1]
  set Y := (N - 2 : ℂ) * onPattern hN w [0, 1, 2, 0, 1, 2]
  set Z := (N - 2 : ℂ) * onPattern hN w [0, 1, 0, 2, 1, 2]
  have hbasic : basicValues hN w = ![X, Y, Z, Z, Z] := by rw [basicValues_eq, hz₁, hz₂]
  have hbasic' : basicValues hN (fun J => w J.reverse) = ![X, Y, Z, Z, Z] := by
    rw [basicValues_eq, hcomp, hcomp, hcomp, hcomp, hcomp,
      hwp [0, 1, 0, 1, 0, 1].reverse [0, 1, 0, 1, 0, 1] (by decide),
      hwp [0, 1, 2, 0, 1, 2].reverse [0, 1, 2, 0, 1, 2] (by decide),
      hwp [0, 1, 0, 2, 1, 2].reverse [0, 1, 0, 2, 1, 2] (by decide),
      hwp [0, 1, 2, 0, 2, 1].reverse [0, 1, 2, 1, 0, 2] (by decide),
      hwp [0, 1, 2, 1, 0, 2].reverse [0, 1, 2, 0, 2, 1] (by decide), hz₁, hz₂]
  set v := glue w w
  have hvfix : M.IsFixed 6 v := hfix.glue hfix
  have hv : IsHalfHighest v := hw.glue hw
  obtain ⟨q, hq, horth⟩ := exists_orthogonal_split 6 v
  have hhfix := hvfix.sub (hq.isFixed M)
  have hh := hhfix.isCyclicallyHighest hS horth hlow
  have hcrossing := hv.rotation_relation hN (crossing_eq_of_rotate_eq hN
    (by rwa [sub_sub_cancel]) hh.map_perm fun J hJ => rotate_eq hN hhfix hh hlow hJ)
  have hmerge := hv.merge_relation hN (hlow 4 (by norm_num) _
    (((hvfix.merge (by norm_num)).rotate.merge (by norm_num))))
  have hcap := hv.inner_cap_relation hN (hlow 4 (by norm_num) _
    ((hvfix.merge (by norm_num)).cap (by norm_num)))
  have value : ∀ {m : ℕ} {T : GramTable} (p q : Pattern), T.IsTableOf m p q.reverse →
      (m ≤ 3 ∧ p.length = 3 ∧ q.reverse.length = 3 ∧ (∀ i ∈ p, i < m) ∧ ∀ i ∈ q.reverse, i < m) →
        onPattern hN v (p ++ q) = T.value N m ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    fun p q hT hp => by
      rw [onPattern_glue hN w w p q hp.2.1, gram_eq_table hw hrev hN hp hT, hbasic, hbasic']
  have hzShared : onPattern hN v [0, 1, 0, 2, 1, 2] =
      tableShared.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 0] [2, 1, 2] tableShared_isTableOf (by decide)
  have hzRotated : onPattern hN v [0, 1, 2, 0, 2, 1] =
      tableRotated.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 2] [0, 2, 1] tableRotated_isTableOf (by decide)
  have hRepeated : onPattern hN v [0, 1, 0, 0, 1, 0] =
      tableRepeated.value N 2 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 0] [0, 1, 0] tableRepeated_isTableOf (by decide)
  have hDistinct : onPattern hN v [0, 1, 2, 2, 1, 0] =
      tableDistinct.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 2] [2, 1, 0] tableDistinct_isTableOf (by decide)
  have hLeft : onPattern hN v [0, 1, 2, 2, 0, 1] =
      tableLeftSwap.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 2] [2, 0, 1] tableLeftSwap_isTableOf (by decide)
  have hRight : onPattern hN v [0, 1, 2, 1, 2, 0] =
      tableRightSwap.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] :=
    value [0, 1, 2] [1, 2, 0] tableRightSwap_isTableOf (by decide)
  rw [hRepeated, hDistinct] at hmerge
  rw [hRepeated, hDistinct, hLeft] at hcap
  rw [hRepeated, hRight, hzShared, hzRotated] at hcrossing
  obtain ⟨hX, hY, hZ⟩ := eq_zero_of_glue_relations hN (tableRepeated_value hN X Y Z)
    (tableDistinct_value hN X Y Z) (tableLeftSwap_value hN X Y Z) (tableRightSwap_value hN X Y Z)
    (tableShared_value hN X Y Z) (tableRotated_value hN X Y Z) hmerge hcap hcrossing
  refine hw.eq_zero_of_basicValues hN ?_ hI
  rw [hbasic, hX, hY, hZ]
  ext i
  fin_cases i <;> simp

theorem _root_.MaxQSub.General.IsCyclicallyHighest.eq_zero_of_two_three_five {k : ℕ}
    (hw : IsCyclicallyHighest k w) (hN : 6 ≤ N) (hk : k = 2 ∨ k = 3 ∨ k = 5) {I : Word N}
    (hI : I.length = k) : w I = 0 := by
  refine hw.eq_zero hN (by omega) (by omega) (fun p hp _ hred hpivot => ?_) hI
  exfalso
  have hnot : ∀ P x Q, p = P ++ x :: Q → x ∈ P ∨ x ∈ Q := fun P x Q h => by
    simpa using pivotFrom_eq_none hpivot h
  rcases hk with rfl | rfl | rfl
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hp
    have ha := hnot [] a _ rfl
    simp_all [cyclicallyReduced]
  · obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hp
    have ha := hnot [] a _ rfl
    simp_all [cyclicallyReduced]
  · match p, hp with
    | [a, b, c, d, e], _ =>
      have ha := hnot [] a _ rfl
      have hb := hnot [a] b _ rfl
      have hc := hnot [a, b] c _ rfl
      have hd := hnot [a, b, c] d _ rfl
      have he := hnot [a, b, c, d] e _ rfl
      simp [cyclicallyReduced] at hred ha hb hc hd he
      grind

theorem _root_.MaxQSub.General.IsCyclicallyHighest.eq_zero_of_four
    (hw : IsCyclicallyHighest 4 w) (hN : 6 ≤ N) (h : onPattern hN w [0, 1, 0, 1] = 0) {I : Word N}
    (hI : I.length = 4) : w I = 0 := by
  refine hw.eq_zero hN (by norm_num) (by norm_num) (fun p hp hlt hred hpivot => ?_) hI
  have hnot : ∀ P x Q, p = P ++ x :: Q → x ∈ P ∨ x ∈ Q := fun P x Q h => by
    simpa using pivotFrom_eq_none hpivot h
  obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.1 hp
  have ha := hnot [] a _ rfl
  have hb := hnot [a] b _ rfl
  simp [cyclicallyReduced] at hred ha hb
  obtain ⟨rfl, rfl⟩ : a = c ∧ b = d := by grind
  rw [← h]
  refine onPattern_congr hw.map_perm hN (by norm_num) [a, b, a, b] _ ⟨rfl, hlt, by decide, ?_⟩
  simp [List.idxOf_cons, hred]

theorem isClassical_of_isFirstDifference (hN : 6 ≤ N) (hS : M.ContainsSym) {k : ℕ} (hk : k ≤ 6)
    {z : Word N → ℂ} (h : M.IsFirstDifference k z) : M.IsClassical := by
  obtain ⟨w, hfix, -, ⟨I, hI, hne⟩, horth, hw⟩ := h.exists_split hS
  have hlow : ∀ j < k, ∀ y, M.IsFixed j y → IsNoncrossing j y := fun j hj y hy =>
    isNoncrossing_iff.2 (h.lower j hj y hy)
  obtain rfl | rfl | hk' | rfl | rfl : k = 0 ∨ k = 1 ∨ (k = 2 ∨ k = 3 ∨ k = 5) ∨ k = 4 ∨ k = 6 := by
    omega
  · refine absurd ?_ hne
    rw [List.length_eq_zero_iff.1 hI]
    simpa [pair, sum_words_zero] using horth _ .unit
  · refine absurd ?_ hne
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hI
    have hsum : ∑ b, w [b] = 0 := hw.cap_at (I := []) (J := []) rfl
    have hconst : ∀ b, w [b] = w [a] := fun b => by
      simpa using (hw.map_perm (Equiv.swap a b) [a] rfl)
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 (by omega))
  · exact absurd (hw.eq_zero_of_two_three_five hN hk' hI) hne
  · exact isClassical_of_four hN hfix hw fun h₀ => hne (hw.eq_zero_of_four hN h₀ hI)
  · exact absurd (eq_zero_of_six hN hS hfix hw hlow hI) hne

theorem isClassical_of_fixed_not_free (hN : 6 ≤ N) (hS : M.ContainsSym) {k : ℕ} (hk : k ≤ 6)
    {z : Word N → ℂ} (hz : M.IsFixed k z)
    (hfree : ¬ ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I []) : M.IsClassical := by
  classical
  have hex : ∃ j, ∃ y, M.IsFixed j y ∧
      ¬ ∃ T, IsFree 0 j T ∧ ∀ I, I.length = j → y I = T I [] := ⟨k, z, hz, hfree⟩
  obtain ⟨y, hy, hyfree⟩ := Nat.find_spec hex
  refine isClassical_of_isFirstDifference hN hS ((Nat.find_min' hex ⟨z, hz, hfree⟩).trans hk)
    (z := y) ⟨hy, hyfree, fun j hj x hx => ?_⟩
  by_contra hx'
  exact Nat.find_min hex hj ⟨x, hx, hx'⟩

end MagicUnitary

end MaxQSub.General
