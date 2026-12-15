import MaxQSub.General.Values
import MaxQSub.General.Sharp
import MaxQSub.General.Comparison

namespace MaxQSub.General

open scoped InnerProductSpace
open Matrix Function

namespace MagicUnitary

variable {N : ℕ} {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {x : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : M.SpectralState x}
  {ι : A →ₗ[ℂ] H} {p q r s t k m : ℕ} {w z : Word N → ℂ}

theorem value_congr {z z' : Word N → ℂ} (h : ∀ L, L.length = s + t → z L = z' L) :
    M.value ι s t z = M.value ι s t z' := by
  rw [value_eq, value_eq]
  refine Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun L hL => ?_
  rw [h _ (by simp [mem_words.1 hK, mem_words.1 hL])]

theorem value_sub_smul (β : ℂ) (z z' : Word N → ℂ) :
    M.value ι s t (z - β • z') = M.value ι s t z - β * M.value ι s t z' := by
  simp [value_eq, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem value_smul (β : ℂ) (z : Word N → ℂ) :
    M.value ι s t (β • z) = β * M.value ι s t z := by
  simp [value_eq, Finset.mul_sum, mul_assoc]

theorem exotic_conjReverse (h : k = r + s) (hw : M.IsExotic k w) (hlow : M.IsFreeBelow k) :
    M.IsFixed (s + r) (conjReverse w) ∧ IsKilled (2 * s - 1) (s + r) (conjReverse w) ∧
      mass (s + r) (conjReverse w) = mass k w := by
  subst h
  have hw' : M.IsExotic (s + r) (conjReverse w) := by
    rw [add_comm]
    exact hw.conjReverse
  rw [add_comm] at hlow
  refine ⟨hw'.fixed, fun i hi I hI => hw'.isKilled hlow i (by omega) I hI, ?_⟩
  rw [add_comm s r, mass_conjReverse]

theorem plainDifference_mass_value (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hw : M.IsExotic (r + s) w) (hlow : M.IsFreeBelow (r + s)) (hsr : s < r) :
    mass (2 * r) (plainDifference r s w) =
      mass (r + s) w ^ 2 * (1 / dimension (N : ℝ) s - 1 / dimension (N : ℝ) r) ∧
    M.value ι 0 (2 * r) (plainDifference r s w) =
      ((mass (r + s) w * (dimensionRatio (N : ℝ) x s - dimensionRatio (N : ℝ) x r) : ℝ) : ℂ) := by
  obtain ⟨hfix, hkill, hmass⟩ := exotic_conjReverse rfl hw hlow
  have hfree : IsNoncrossing (2 * s) (gramVector s r (conjReverse w)) :=
    hlow _ (by omega) _ hfix.gramVector
  refine ⟨?_, ?_⟩
  · rw [(plainDifference_spec hN hw.fixed fun i hi => hw.isKilled hlow i (by omega)).2.2,
      mass_gramVector, mass_gramVector_eq hN hkill hfree, hmass]
    ring
  · rw [plainDifference, value_sub_smul, value_congr (s := 0) (t := 2 * r)
      fun L hL => vec_kernelMatrix s w (by omega), value_gramVector hι,
      gramValue_transfer (by omega) (by omega) (w' := conjReverse w) (by simpa using hw.fixed)
        (fun P Q I J hP hQ => by
          simp [conjReverse, List.length_eq_zero_iff.1 hP, List.length_eq_zero_iff.1 hQ]),
      ← value_gramVector hι, value_congr (s := 0) (t := 2 * s)
        (z' := ((mass (s + r) (conjReverse w) / dimension (N : ℝ) s : ℝ) : ℂ) •
          vec (partialProjection N s (2 * s - 1)))
        fun L hL => gramVector_eq hN hkill hfree (by omega), value_smul, value_vec hι, value_vec hι,
      (traceValue_projections hN hι s).1, (traceValue_projections hN hι r).1, hmass, dimensionRatio,
      dimensionRatio]
    push_cast
    ring

theorem endedDifference_mass_value (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hw : M.IsExotic (r + 1 + s) w) (hlow : M.IsFreeBelow (r + 1 + s)) (hsr : s < r) :
    mass (2 * r + 1) (endedDifference r s w) = mass (r + 1 + s) w ^ 2 *
      ((1 / endedDimension (N : ℝ) s - 1 / endedDimension (N : ℝ) r) / N) ∧
    M.value ι 0 (2 * r + 1) (endedDifference r s w) = ((mass (r + 1 + s) w *
      (x / N * (endedRatio (N : ℝ) x s - endedRatio (N : ℝ) x r)) : ℝ) : ℂ) := by
  obtain ⟨hfix, hkill, hmass⟩ := exotic_conjReverse (r := r) (s := s + 1) (by ring) hw hlow
  have hfix' : M.IsFixed (s + 1 + r) (conjReverse w) := hfix
  have hfree : IsNoncrossing (2 * s + 1)
      (lower (2 * s + 1) (gramVector (s + 1) r (conjReverse w))) := by
    refine hlow _ (by omega) _ ?_
    rw [lower_odd]
    exact IsFixed.merge (by omega) hfix'.gramVector
  refine ⟨?_, ?_⟩
  · rw [(endedDifference_spec hN hw.fixed fun i hi => hw.isKilled hlow i (by omega)).2.2,
      mass_lower_gramVector, mass_lower_gramVector_eq hN hkill hfree, hmass]
    field_simp
  · rw [endedDifference, value_sub_smul, value_congr (s := 0) (t := 2 * r + 1)
      fun L hL => lower_congr (m := 2 * r + 1) (by omega)
        (fun J hJ => vec_kernelMatrix s w hJ) (by omega), value_lower_gramVector hι,
      gramValue_transfer (by omega) (by omega) (w' := conjReverse w)
        (by convert hw.fixed using 1; ring)
        (fun P Q I J hP hQ => by
          obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hQ
          simp [conjReverse, List.length_eq_zero_iff.1 hP]),
      ← value_lower_gramVector hι, value_congr (s := 0) (t := 2 * s + 1)
        (z' := ((mass (s + 1 + r) (conjReverse w) / (N * endedDimension (N : ℝ) s) : ℝ) : ℂ) •
          lower (2 * s + 1) (vec (partialProjection N (s + 1) (2 * s))))
        fun L hL => lower_gramVector_eq hN hkill hfree (by omega), value_smul,
      value_lower_vec hι (commute_partialProjection_letterIs _ (by omega) le_rfl),
      value_lower_vec hι (commute_partialProjection_letterIs _ (by omega) le_rfl),
      (traceValue_projections hN hι s).2, (traceValue_projections hN hι r).2, hmass, endedRatio,
      endedRatio]
    push_cast
    field_simp

theorem innerDifference_mass_value (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hw : M.IsExotic (r + 2 + s) w) (hlow : M.IsFreeBelow (r + 2 + s)) (hsr : s < r) :
    mass (2 * r + 2) (innerDifference r s w) = mass (r + 2 + s) w ^ 2 *
      ((1 / dimension (N : ℝ) (s + 1) - 1 / dimension (N : ℝ) (r + 1)) / N) ∧
    M.value ι 1 (2 * r + 1) (innerDifference r s w) = ((mass (r + 2 + s) w *
      (x / N * (dimensionRatio (N : ℝ) x (s + 1) - dimensionRatio (N : ℝ) x (r + 1))) : ℝ) : ℂ) := by
  have hexotic : M.IsExotic (s + 2 + r) (rotate (conjReverse w)) := by
    convert hw.conjReverse.rotate using 1
    ring
  have hlow' : M.IsFreeBelow (s + 2 + r) := by
    convert hlow using 1
    ring
  have hkill : IsKilled (2 * (s + 2) - 1) (s + 2 + r) (rotate (conjReverse w)) :=
    fun i hi => hexotic.isKilled hlow' i (by omega)
  have hmass : mass (s + 2 + r) (rotate (conjReverse w)) = mass (r + 2 + s) w := by
    rw [mass_rotate, mass_conjReverse]
    congr 1
    ring
  have hfree : IsNoncrossing (2 * s + 2)
      (closeEnds (lower (2 * s + 3) (gramVector (s + 2) r (rotate (conjReverse w))))) := by
    refine hlow _ (by omega) _ ?_
    rw [show 2 * s + 3 = 2 * (s + 1) + 1 by ring, lower_odd]
    exact IsFixed.merge (by omega) (IsFixed.rotate
      (IsFixed.merge (k := 2 * s + 3) (by omega) hexotic.fixed.gramVector))
  have hcomm := fun r a => commute_innerProjection_letterIs (N := N) (r := r) (x := 0) (.inl rfl) a
  have hcomm' := fun r a =>
    commute_innerProjection_letterIs (N := N) (r := r) (x := Fin.last (r + 1)) (.inr rfl) a
  refine ⟨?_, ?_⟩
  · rw [(innerDifference_spec hN hw.fixed fun i hi => hw.isKilled hlow i (by omega)).2.2,
      mass_closeEnds_gramVector, mass_closeEnds_gramVector_eq hN hkill hfree, hmass]
    field_simp
  · rw [innerDifference, value_sub_smul, value_congr (s := 1) (t := 2 * r + 1)
      fun L hL => closeEnds_gram_congr s w (by omega), value_closeEnds_gramVector hι,
      gramValue_transfer (by omega) (by omega) (w' := rotate (conjReverse w))
        (by convert hw.fixed using 1; ring)
        (fun P Q I J hP hQ => by
          obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hP
          obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hQ
          simp [conjReverse, rotate]),
      ← value_closeEnds_gramVector hι, value_congr (s := 1) (t := 2 * s + 1)
        (z' := ((mass (s + 2 + r) (rotate (conjReverse w)) /
          (N * dimension (N : ℝ) (s + 1)) : ℝ) : ℂ) •
            closeEnds (lower (2 * s + 3) (vec (innerProjection N s))))
        fun L hL => closeEnds_gramVector_eq hN hkill hfree (by omega), value_smul,
      value_closeEnds_vec hι (hcomm s) (hcomm' s), value_closeEnds_vec hι (hcomm r) (hcomm' r),
      traceValue_inner hN hι, traceValue_inner hN hι, hmass, dimensionRatio, dimensionRatio]
    push_cast
    field_simp

section Remainder

theorem lower_iterate {n i : ℕ} (j : ℕ) (z : Word N → ℂ) (hi : i + 2 * j < 2 * n + 1) {I : Word N}
    (hI : I.length = n) :
    lower (i + 2 * j) (rotate^[j] z) I = rotate^[j] (lower i z) I := by
  induction j generalizing I with
  | zero => rfl
  | succ j ih =>
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    simp only [List.length_cons] at hI
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show i + 2 * (j + 1) = i + 2 * j + 2 by ring, lower_succ_rotate _ (by omega),
      ih (by omega) (by simpa using hI)]
    simp [rotate]

theorem IsTwoCut.mass_lower_second_eq (hN : 5 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (hq : 1 ≤ q) :
    mass (p + 1 + q) (lower (2 * (p + 1) + q) z) =
      returnFactor N q * mass (q + 1 + p + 1) (lowerPart q (MagicUnitary.conjReverse z)) := by
  have hlow' : M.IsFreeBelow (q + 1 + p) := by
    convert hlow using 1
    ring
  have hθ := returnFactor_pos hN hq
  rw [mass_lowerPart hN hq (by omega) (hz.conjReverse.isSplit hlow'), mul_inv_cancel_left₀ hθ.ne']
  symm
  rw [show q + 1 + p = p + 1 + q by ring, ← mass_reverse]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [mem_words] at hI
  have := lower_reverse (m := p + 1 + q + 1) (i := q) (by omega) z (I := I) (by omega)
  rw [show 2 * (p + 1 + q + 1) - 2 - q = 2 * (p + 1) + q by omega] at this
  rw [this, ← norm_star, star_lower]
  simp [MagicUnitary.conjReverse]

theorem IsTwoCut.mass_lower_second_le (hN : 5 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (hq : 1 ≤ q) :
    mass (p + 1 + q) (lower (2 * (p + 1) + q) z) ≤
      returnFactor N q * mass (p + 1 + q + 1) z := by
  have hlow' : M.IsFreeBelow (q + 1 + p) := by
    convert hlow using 1
    ring
  have htotal := mass_eq_add hN hq (by omega) (hz.conjReverse.isSplit hlow')
  have hupper := mass_nonneg (q + 1 + p + 1) (upperPart q (MagicUnitary.conjReverse z))
  have hright : mass (q + 1 + p + 1) (MagicUnitary.conjReverse z) = mass (p + 1 + q + 1) z := by
    rw [mass_conjReverse]
    congr 1
    ring
  rw [hz.mass_lower_second_eq hN hlow hq, ← hright, htotal]
  have := mul_nonneg (returnFactor_pos hN hq).le hupper
  linarith

theorem lower_endedDifference (hN : 4 ≤ N) (hm : 1 ≤ m) (hw : M.IsExotic (2 * m) w)
    (hlow : M.IsFreeBelow (2 * m)) {L : Word N} (hL : L.length = 2 * m) :
    lower (2 * m) (endedDifference m (m - 1) w) L = plainDifference m m w L := by
  have hk : 2 * m = m + m := by ring
  have hk' : 2 * m = m + 1 + (m - 1) := by omega
  have hended := endedDifference_spec (r := m) (s := m - 1) hN (by rw [← hk']; exact hw.fixed)
    (by rw [← hk']; exact fun i hi => hw.isKilled hlow i (by omega))
  have hplain := plainDifference_spec (r := m) (s := m) hN (by rw [← hk]; exact hw.fixed)
    (by rw [← hk]; exact fun i hi => hw.isKilled hlow i (by omega))
  have hcap : ∀ L, L.length = 2 * m → lower (2 * m) (lower (2 * m + 1)
      (vec (kernelMatrix (m + 1) (intervalGram (m - 1) w)))) L =
        vec (kernelMatrix m (intervalGram m w)) L := fun L hL => by
    obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
    have happend := cap_append (lower (2 * m + 1)
      (vec (kernelMatrix (m + 1) (intervalGram (m - 1) w)))) (List.ofFn g) (List.ofFn h).reverse
    rw [List.length_ofFn] at happend
    rw [lower_even, happend, vec_kernelMatrix m w hL, gramVector_append w (by simp), intervalGram]
    have hsum := sum_words_succ (m - 1) fun J => w (List.ofFn g ++ J) * star (w (List.ofFn h ++ J))
    rw [Nat.sub_add_cancel hm] at hsum
    rw [hsum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lower_congr (m := 2 * m + 1) (by omega) (fun J hJ => vec_kernelMatrix (m - 1) w hJ)
      (by simp; omega), lower_gramVector w (by simp), List.reverse_reverse]
  have hexotic := (hended.1.lower (n := 2 * m) (i := 2 * m) (by omega)).sub hplain.1
  have hfree : IsNoncrossing (2 * m) (lower (2 * m) (endedDifference m (m - 1) w) -
      plainDifference m m w) := by
    have h₁ : IsNoncrossing (2 * m)
        (lower (2 * m) (lower (2 * m + 1) (vec (partialProjection N (m + 1) (2 * m))))) :=
      ((isNoncrossing_vec_partialProjection (r := m + 1) (n := 2 * m) (by omega)).lower
        (k := 2 * m + 1) (by omega)).lower (by omega)
    have h₂ : IsNoncrossing (2 * m) (vec (partialProjection N m (2 * m - 1))) :=
      isNoncrossing_vec_partialProjection le_rfl
    refine ((h₂.smul ((mass (m + m) w / dimension (N : ℝ) m : ℝ) : ℂ)).add
      (h₁.smul (-((mass (m + 1 + (m - 1)) w / (N * endedDimension (N : ℝ) m) : ℝ) : ℂ)))).congr
        fun L hL => ?_
    rw [Pi.sub_apply, endedDifference, lower_sub_smul, hcap L hL, plainDifference, Pi.sub_apply,
      Pi.smul_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact sub_eq_zero.1 (hexotic.eq_zero_of_isNoncrossing hfree hL)

theorem exists_evenCut (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) (hm : 4 ≤ m)
    (hw : M.IsExotic (2 * m) w) (hlow : M.IsFreeBelow (2 * m)) : ∃ p q z, p + q + 1 = 2 * m ∧
      (Even m ∧ p = m + 1 ∨ ¬ Even m ∧ p + 2 = m) ∧ M.IsTwoCut p q z ∧
      mass (p + 1 + q + 1) z = mass (2 * m) w ^ 2 * evenMass (N : ℝ) m ∧
      M.value ι (p + 1) (q + 1) z = ((mass (2 * m) w *
        (x / N * (endedRatio (N : ℝ) x (m - 1) - endedRatio (N : ℝ) x m)) : ℝ) : ℂ) ∧
      mass (p + 1 + q) (lower (2 * (p + 1) + q) z) = mass (2 * m) (plainDifference m m w) := by
  have hk : m + 1 + (m - 1) = 2 * m := by omega
  obtain ⟨hexotic, hcut, -⟩ := endedDifference_spec (r := m) (s := m - 1) hN
    (by rw [hk]; exact hw.fixed) (by rw [hk]; exact fun i hi => hw.isKilled hlow i (by omega))
  obtain ⟨hmass, hvalue⟩ := endedDifference_mass_value (r := m) (s := m - 1) hN hι
    (by rwa [hk]) (by rwa [hk]) (by omega)
  rw [hk] at hmass hvalue
  have hcyclic := isCyclic_of_isCut hcut
  have build : ∀ j p q, p + q + 1 = 2 * m → p + 1 = 2 * j → 2 * m + 2 * j ≡ p [MOD 2 * m + 1] →
      (Even m ∧ p = m + 1 ∨ ¬ Even m ∧ p + 2 = m) → 2 * m + 2 * j = 2 * (p + 1) + q →
      ∃ p q z, p + q + 1 = 2 * m ∧
      (Even m ∧ p = m + 1 ∨ ¬ Even m ∧ p + 2 = m) ∧ M.IsTwoCut p q z ∧
      mass (p + 1 + q + 1) z = mass (2 * m) w ^ 2 * evenMass (N : ℝ) m ∧
      M.value ι (p + 1) (q + 1) z = ((mass (2 * m) w *
        (x / N * (endedRatio (N : ℝ) x (m - 1) - endedRatio (N : ℝ) x m)) : ℝ) : ℂ) ∧
      mass (p + 1 + q) (lower (2 * (p + 1) + q) z) = mass (2 * m) (plainDifference m m w) := by
    intro j p q hpq hpj hmod hparity hindex
    have hn : p + 1 + q + 1 = 2 * m + 1 := by omega
    refine ⟨p, q, rotate^[j] (endedDifference m (m - 1) w), hpq, hparity, ?_, ?_, ?_, ?_⟩
    · refine IsCyclic.isTwoCut ?_ ?_
      · rw [hn]
        exact isExotic_iterate hexotic j
      · rw [hn]
        exact (hcyclic.iterate (by omega) j).congr hmod
    · rw [hn, mass_iterate, hmass, evenMass]
    · have := value_iterate hι 0 (q + 1) j (endedDifference m (m - 1) w)
      rw [zero_add, show q + 1 + 2 * j = 2 * m + 1 by omega, hvalue] at this
      rw [hpj, this]
    · rw [← hindex, show p + 1 + q = 2 * m by omega, mass_congr fun L hL =>
        lower_iterate (n := 2 * m) j _ (by omega) hL, mass_iterate]
      exact mass_congr fun L hL => lower_endedDifference hN (by omega) hw hlow hL
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · refine build (j + 1) (2 * j + 1) (2 * j - 2) (by omega) (by omega) ?_
      (.inl ⟨by simp, rfl⟩) (by omega)
    rw [show 2 * (2 * j) + 2 * (j + 1) = 2 * j + 1 + (2 * (2 * j) + 1) by ring]
    exact Nat.add_modEq_right
  · refine build j (2 * j - 1) (2 * j + 2) (by omega) (by omega) ?_
      (.inr ⟨by simp, by omega⟩) (by omega)
    rw [show 2 * (2 * j + 1) + 2 * j = 2 * j - 1 + (2 * (2 * j + 1) + 1) by omega]
    exact Nat.add_modEq_right

theorem evenMass_pos (hN : 5 ≤ N) (hm : 1 ≤ m) : 0 < evenMass (N : ℝ) m := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h₁ := endedDimension_pos (by linarith : (4 : ℝ) ≤ N) m
  have h₂ := endedDimension_lt_succ hN' m
  rw [evenMass, Nat.add_sub_cancel]
  have := one_div_lt_one_div_of_lt h₁ h₂
  have : (0 : ℝ) < N := by linarith
  apply div_pos <;> linarith

theorem plainDifference_gram (y : Word N → ℂ) (g h : Fin m → Fin N) :
    intervalGram m y (List.ofFn g) (List.ofFn h) =
      ((mass (2 * m) y / dimension (N : ℝ) m : ℝ) : ℂ) * partialProjection N m (2 * m - 1) g h +
        plainDifference m m y (List.ofFn g ++ (List.ofFn h).reverse) := by
  have hk : m + m = 2 * m := by ring
  rw [plainDifference, Pi.sub_apply, Pi.smul_apply, vec_ofFn, vec_ofFn, hk, smul_eq_mul]
  change _ = _ + (intervalGram m y (List.ofFn g) (List.ofFn h) - _)
  ring

theorem hasRemainder (hN : 5 ≤ N) (hι : φ.IsRepresentation ι) (hm : 4 ≤ m)
    (hlow : M.IsFreeBelow (2 * m)) :
    M.HasRemainder m √(sharedFactor (N : ℝ) (sharedLength m) * evenMass (N : ℝ) m) := by
  intro y hy
  have hk : m + m = 2 * m := by ring
  have hplain := plainDifference_spec (M := M) (r := m) (s := m) (by omega)
    (by rw [hk]; exact hy.fixed)
    (by rw [hk]; exact fun i hi => hy.isKilled hlow i (by omega))
  obtain ⟨p, q, z, hpq, hparity, hz, hmass, -, hlower⟩ := exists_evenCut (by omega) hι hm hy hlow
  have hfactor : returnFactor N q = sharedFactor (N : ℝ) (sharedLength m) := by
    rw [sharedLength]
    rcases hparity with ⟨h, hp⟩ | ⟨h, hp⟩
    · obtain ⟨j, rfl⟩ := h.two_dvd
      rw [ite_eq_left (by simp), show q = 2 * (j - 1) by omega, returnFactor_even (by omega)]
      congr 1
      omega
    · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 h
      rw [ite_eq_right (by simp), show q = 2 * (j + 1) by omega, returnFactor_even (by omega)]
      congr 1
      omega
  have hq : 1 ≤ q := by omega
  have hbound := hz.mass_lower_second_le hN (by convert hlow using 1; omega) hq
  rw [hlower, hmass, hfactor] at hbound
  refine ⟨plainDifference m m y, hplain.1, ?_, plainDifference_gram y⟩
  have hs : 0 < sharedFactor (N : ℝ) (sharedLength m) := hfactor ▸ returnFactor_pos hN hq
  rw [Real.sq_sqrt (mul_nonneg hs.le (evenMass_pos hN (by omega)).le)]
  exact hbound.trans_eq (by ring)

end Remainder

section Comparisons

theorem isTwoCut_iterate {n c : ℕ} (hn : p + 1 + q + 1 = n) (hz : M.IsExotic n z)
    (hcyclic : IsCyclic n c z) (j : ℕ) (hmod : c + 2 * j ≡ p [MOD n]) :
    M.IsTwoCut p q (rotate^[j] z) := by
  subst hn
  exact ((hcyclic.iterate (by omega) j).congr hmod).isTwoCut (isExotic_iterate hz j)

theorem norm_value_sq {v : ℝ} {c : ℂ} (h : c = v) : ‖c‖ ^ 2 = v ^ 2 := by
  rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem oddGap_le (hN : 5 ≤ N) (hι : φ.IsRepresentation ι) (hm : 2 ≤ m)
    (hw : M.IsExotic (2 * m + 1) w) (hunit : mass (2 * m + 1) w = 1)
    (hlow : M.IsFreeBelow (2 * m + 1)) {E : ℝ}
    (estimate : ∀ p z, p + 1 = m → M.IsTwoCut p (m + 1) z →
      ‖M.value ι m (m + 2) z‖ ^ 2 ≤ mass (2 * m + 2) z * E) :
    (dimensionRatio (N : ℝ) x m - dimensionRatio (N : ℝ) x (m + 1)) ^ 2 /
        (1 / dimension (N : ℝ) m - 1 / dimension (N : ℝ) (m + 1)) *
          (if Even m then 1 else x ^ 2 / N) ≤ E := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set Δ := 1 / dimension (N : ℝ) m - 1 / dimension (N : ℝ) (m + 1) with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 (one_div_lt_one_div_of_lt (dimension_pos (by linarith) m)
    (dimension_lt_succ hN' m))
  obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
  · have hk : 2 * j + 1 + 2 * j = 2 * (2 * j) + 1 := by ring
    obtain ⟨hexotic, hcut, -⟩ := plainDifference_spec (M := M) (w := w) (r := 2 * j + 1) (s := 2 * j) (by omega)
      (by rw [hk]; exact hw.fixed) (by rw [hk]; exact fun i hi => hw.isKilled hlow i (by omega))
    obtain ⟨hmass, hvalue⟩ := plainDifference_mass_value (r := 2 * j + 1) (s := 2 * j) (by omega)
      hι (by rwa [hk]) (by rwa [hk]) (by omega)
    rw [hk, hunit] at hmass hvalue
    have hz := isTwoCut_iterate (n := 2 * (2 * j + 1)) (p := 2 * j - 1) (q := 2 * j + 1) (by omega) hexotic
      (isCyclic_of_isCut hcut) j (by
        rw [show 2 * (2 * j + 1) - 1 + 2 * j = 2 * j - 1 + 2 * (2 * j + 1) by omega]
        exact Nat.add_modEq_right)
    have hbound := estimate _ _ (by omega) hz
    have hrot := value_iterate hι 0 (2 * j + 2) j (plainDifference (2 * j + 1) (2 * j) w)
    rw [zero_add, show 2 * j + 2 + 2 * j = 2 * (2 * j + 1) by ring, hvalue] at hrot
    rw [norm_value_sq hrot, mass_iterate, show 2 * (2 * j) + 2 = 2 * (2 * j + 1) by ring,
      hmass] at hbound
    rw [ite_eq_left (by simp), mul_one, div_le_iff₀ hΔ]
    linarith
  · have hk : 2 * j + 1 + 2 + 2 * j = 2 * (2 * j + 1) + 1 := by ring
    obtain ⟨hexotic, hcut, -⟩ := innerDifference_spec (M := M) (w := w) (r := 2 * j + 1) (s := 2 * j) (by omega)
      (by rw [hk]; exact hw.fixed) (by rw [hk]; exact fun i hi => hw.isKilled hlow i (by omega))
    obtain ⟨hmass, hvalue⟩ := innerDifference_mass_value (r := 2 * j + 1) (s := 2 * j) (by omega)
      hι (by rwa [hk]) (by rwa [hk]) (by omega)
    rw [hk, hunit] at hmass hvalue
    have hz := isTwoCut_iterate (n := 2 * (2 * j + 1) + 2) (p := 2 * j) (q := 2 * j + 2) (by omega) hexotic
      (isCyclic_innerDifference (by omega) (2 * j) (by
        rw [hk]; exact fun i hi => hw.isKilled hlow i (by omega)) hcut) j (by rw [zero_add])
    have hbound := estimate _ _ rfl hz
    have hrot := value_iterate hι 1 (2 * j + 3) j (innerDifference (2 * j + 1) (2 * j) w)
    rw [show 2 * j + 3 + 2 * j = 2 * (2 * j + 1) + 1 by ring, hvalue, add_comm 1 (2 * j)] at hrot
    rw [norm_value_sq hrot, mass_iterate, hmass] at hbound
    rw [ite_eq_right (by simp), div_mul_div_comm, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hbound (sq_nonneg (N : ℝ))
    rw [← hΔdef] at this
    field_simp at this ⊢
    linarith

theorem oddComparison (hN : 5 ≤ N) (hι : φ.IsRepresentation ι) {U : ℕ → ℝ}
    (hlist : IsList x U fun K => ι (M.right K)) (hm : 2 ≤ m)
    (hw : M.IsExotic (2 * m + 1) w) (hunit : mass (2 * m + 1) w = 1)
    (hlow : M.IsFreeBelow (2 * m + 1)) : OddComparison N x U m :=
  oddGap_le hN hι hm hw hunit hlow fun p z hp hz => by
    subst hp
    have := hz.norm_dot_le hN (by convert hlow using 1; ring) hlist.reverse hlist (by omega)
      (by omega)
    rwa [show p + 1 + (p + 1 + 1) + 1 = 2 * (p + 1) + 2 by ring] at this

theorem evenComparison (hN : 5 ≤ N) (hι : φ.IsRepresentation ι) {U : ℕ → ℝ}
    (hlist : IsList x U fun K => ι (M.right K)) (hm : 4 ≤ m)
    (hw : M.IsExotic (2 * m) w) (hunit : mass (2 * m) w = 1) (hlow : M.IsFreeBelow (2 * m)) :
    EvenComparison N x U m := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hC := evenMass_pos hN (by omega : 1 ≤ m)
  obtain ⟨p, q, z, hpq, hparity, hz, hmass, hvalue, -⟩ := exists_evenCut (by omega) hι hm hw hlow
  rw [hunit, one_pow, one_mul] at hmass
  rw [hunit, one_mul] at hvalue
  set v := x / N * (endedRatio (N : ℝ) x (m - 1) - endedRatio (N : ℝ) x m) with hv
  have hoperator : IsOperatorBound H M m (operatorBound (N : ℝ) m) := by
    have hbound := exists_isOperatorBound (H := H) (by omega) (Real.sqrt_nonneg _)
      (hasRemainder hN hι hm hlow)
    have hs : 0 ≤ sharedFactor (N : ℝ) (sharedLength m) * evenMass (N : ℝ) m := by
      refine mul_nonneg ?_ hC.le
      have hlength : 1 ≤ sharedLength m := by
        rw [sharedLength]
        split_ifs <;> omega
      rw [← returnFactor_even hlength]
      exact (returnFactor_pos hN (by omega)).le
    rwa [Real.sq_sqrt hs] at hbound
  have estimate : ∀ p z Y θ, p + 2 = m → M.IsTwoCut p (p + 3) z →
      mass (p + 1 + (p + 3) + 1) z = evenMass (N : ℝ) m → ‖M.value ι (p + 1) (p + 4) z‖ ^ 2 = v ^ 2 →
      eigenvalue x p ^ 2 / returnFactor N p = θ → 0 ≤ Y → (∀ T : Word N → H,
        IsSplit (p + 3) (p + 3) T → ‖dot (p + 4) T fun K => ι (M.right K)‖ ^ 2 ≤
          mass (p + 4) T * Y) →
      x ^ 2 * (endedRatio (N : ℝ) x (m - 1) - endedRatio (N : ℝ) x m) ^ 2 /
        (N ^ 2 * evenMass (N : ℝ) m) ≤ θ * U m ^ 2 * operatorBound (N : ℝ) m ^ 2 +
          U (m - 1) * Y / dimension (N : ℝ) (m - 1) := by
    rintro p z Y θ rfl hz hmass hvalue rfl hY hbound
    have := hz.norm_dot_even_le hN (by omega) hlow hlist.reverse hlist (isRecut hι) hoperator hY
      hbound
    rw [hmass] at this
    rw [show p + 2 - 1 = p + 1 by omega, div_le_iff₀ (by positivity)]
    have h := hvalue.symm.trans_le this
    rw [hv, show p + 2 - 1 = p + 1 by omega] at h
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (N : ℝ))
    field_simp at this ⊢
    linarith
  have hratio : dimensionRatio (N : ℝ) x 1 = (x - 1) / (N - 1) := rfl
  rw [EvenComparison]
  rcases hparity with ⟨heven, hp⟩ | ⟨hodd, hp⟩
  · obtain ⟨j, rfl⟩ := heven.two_dvd
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain rfl : p = 2 * j + 3 := by omega
    obtain rfl : q = 2 * j := by omega
    rw [ite_eq_left heven, ite_eq_left heven]
    refine estimate (2 * j) (conjReverse z) _ _ (by ring) hz.conjReverse ?_ ?_ ?_ ?_ ?_
    · rw [mass_conjReverse, ← hmass]
      congr 1
      ring
    · rw [← star_value, norm_star]
      exact norm_value_sq hvalue
    · rw [eigenvalue, ite_eq_left (by omega), returnFactor_even (by omega)]
      congr 2
      omega
    · rw [hratio]
      have hodd := (isList_right (by omega) hι).nonneg 1 le_rfl
      rw [show 1 = 2 * 0 + 1 from rfl, upperBound_odd, endedDimension, mul_one] at hodd
      have hprod : 0 ≤ x * (N - x) := by
        have := mul_nonneg hodd hNpos.le
        field_simp at this
        linarith
      have hx : 0 ≤ x := by nlinarith
      have hx' : x ≤ N := by nlinarith
      refine mul_nonneg (dimension_pos (by linarith) _).le (sub_nonneg.2 ?_)
      rw [div_pow, div_le_one (by nlinarith)]
      nlinarith
    · intro T hT
      have := norm_dot_right_special_le (j := j + 1) (by omega) hι hT
      rw [show 2 * (j + 1) / 2 + 1 = j + 1 + 1 by omega, hratio]
      exact this
  · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.1 hodd
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain rfl : p = 2 * j + 1 := by omega
    obtain rfl : q = 2 * j + 1 + 3 := by omega
    rw [ite_eq_right hodd, ite_eq_right hodd]
    refine estimate (2 * j + 1) z _ _ (by ring) hz hmass (norm_value_sq hvalue) ?_ ?_ ?_
    · rw [eigenvalue, ite_eq_right (by omega), returnFactor_odd, one_pow]
      congr 2
      omega
    · exact add_nonneg (hlist.nonneg _ (by omega)) (lowerBound_nonneg hN hlist (by omega))
    · intro T hT
      exact hlist.norm_dot_le_of_isSplit hN (by omega) hT

theorem sqrt_mul_split {L C A : ℝ} (hL : 0 ≤ L) (hC : 0 < C) :
    √(L * A) = √(L / C) * √(C * A) := by
  rw [← Real.sqrt_mul (div_nonneg hL hC.le)]
  congr 1
  field_simp

theorem splitComparison (hN : 5 ≤ N) (hι : φ.IsRepresentation ι) {U : ℕ → ℝ}
    (hlist : IsList x U fun K => ι (M.right K)) (hj : 1 ≤ j)
    (hw : M.IsExotic (2 * (2 * j + 2)) w) (hunit : mass (2 * (2 * j + 2)) w = 1)
    (hlow : M.IsFreeBelow (2 * (2 * j + 2))) : SplitComparison N x U (2 * j + 2) := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hC := evenMass_pos hN (by omega : 1 ≤ 2 * j + 2)
  have hθ := returnFactor_pos hN (by omega : 1 ≤ 2 * j)
  rw [returnFactor_even hj] at hθ
  have hc := isOperatorBound_operatorNorm (H := H) (M := M) (m := 2 * j + 2)
  have hc0 := hc.nonneg
  have hUm := hlist.nonneg (2 * j + 2) (by omega)
  have hY : 0 ≤ U (2 * j + 3 + 1) + lowerBound (N : ℝ) x U (2 * j + 3 + 1) :=
    add_nonneg (hlist.nonneg _ (by omega)) (lowerBound_nonneg hN hlist (by omega))
  have hU' := hlist.nonneg (2 * j + 1) (by omega)
  have hd' := dimension_pos (by linarith : (4 : ℝ) ≤ N) (2 * j + 1)
  have key : ∀ w', M.IsExotic (2 * (2 * j + 2)) w' → mass (2 * (2 * j + 2)) w' = 1 →
      ∃ s t : ℝ, ∃ r, 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧ M.IsExotic (2 * (2 * j + 2)) r ∧
        (∀ g h : Fin (2 * j + 2) → Fin N, intervalGram (2 * j + 2) w' (List.ofFn g) (List.ofFn h) =
          ((mass (2 * (2 * j + 2)) w' / dimension (N : ℝ) (2 * j + 2) : ℝ) : ℂ) *
            partialProjection N (2 * j + 2) (2 * (2 * j + 2) - 1) g h +
              r (List.ofFn g ++ (List.ofFn h).reverse)) ∧
        √(mass (2 * (2 * j + 2)) r) =
          s * √(sharedFactor (N : ℝ) j * evenMass (N : ℝ) (2 * j + 2)) ∧
        x * (endedRatio (N : ℝ) x (2 * j + 1) - endedRatio (N : ℝ) x (2 * j + 2)) / N ≤
          operatorNorm H M (2 * j + 2) * s *
            √(x ^ 2 / sharedFactor (N : ℝ) j * evenMass (N : ℝ) (2 * j + 2)) * U (2 * j + 2) +
          t * √(evenMass (N : ℝ) (2 * j + 2) * (U (2 * j + 1) *
            (U (2 * j + 3 + 1) + lowerBound (N : ℝ) x U (2 * j + 3 + 1)) /
              dimension (N : ℝ) (2 * j + 1))) := by
    intro w' hw' hunit'
    obtain ⟨p, q, z, hpq, hparity, hz, hmass, hvalue, hlower⟩ :=
      exists_evenCut (by omega) hι (by omega) hw' hlow
    rw [hunit', one_pow, one_mul] at hmass
    rw [hunit', one_mul] at hvalue
    obtain ⟨-, rfl⟩ | ⟨hodd, -⟩ := hparity
    swap
    · exact absurd ⟨j + 1, by ring⟩ hodd
    obtain rfl : q = 2 * j := by omega
    have hk : 2 * j + 2 + (2 * j + 2) = 2 * (2 * j + 2) := by ring
    have hplain := plainDifference_spec (M := M) (r := 2 * j + 2) (s := 2 * j + 2) (by omega)
      (by rw [hk]; exact hw'.fixed)
      (by rw [hk]; exact fun i hi => hw'.isKilled hlow i (by omega))
    have hlow' : M.IsFreeBelow (2 * j + 2 + 1 + 1 + 2 * j) := by
      convert hlow using 1
      ring
    have hlow'' : M.IsFreeBelow (2 * j + 1 + (2 * j + 3)) := by
      convert hlow using 1
      ring
    have hZ := hz.conjReverse
    have hsplit := mass_eq_add hN (by omega : 1 ≤ 2 * j) (by omega) (hZ.isSplit hlow'')
    have hremainder := hz.mass_lower_second_eq hN hlow' (by omega : 1 ≤ 2 * j)
    rw [hlower, returnFactor_even hj] at hremainder
    have hbound := hZ.norm_dot_even_le_add hN (by omega) (by convert hlow using 1)
      hlist.reverse hlist (isRecut hι) hc hY fun T hT => hlist.norm_dot_le_of_isSplit hN
        (by omega) hT
    rw [eigenvalue, ite_eq_left (by omega), returnFactor_even hj] at hbound
    have hnorm : ‖M.value ι (2 * j + 1) (2 * j + 4) (conjReverse z)‖ =
        |x * (endedRatio (N : ℝ) x (2 * j + 1) - endedRatio (N : ℝ) x (2 * j + 2)) / N| := by
      rw [← star_value, norm_star, hvalue, Complex.norm_real, Real.norm_eq_abs,
        show 2 * j + 2 - 1 = 2 * j + 1 by omega]
      congr 1
      ring
    have htotal : mass (2 * j + 1 + (2 * j + 3) + 1) (conjReverse z) =
        evenMass (N : ℝ) (2 * j + 2) := by
      rw [mass_conjReverse]
      convert hmass using 2
      ring
    rw [hsplit] at htotal
    have hL := mass_nonneg (2 * j + 1 + (2 * j + 3) + 1) (lowerPart (2 * j) (conjReverse z))
    have hR := mass_nonneg (2 * j + 1 + (2 * j + 3) + 1) (upperPart (2 * j) (conjReverse z))
    generalize mass (2 * j + 1 + (2 * j + 3) + 1) (lowerPart (2 * j) (conjReverse z)) = L
      at hL htotal hremainder hbound
    generalize mass (2 * j + 1 + (2 * j + 3) + 1) (upperPart (2 * j) (conjReverse z)) = R
      at hR htotal hbound
    refine ⟨√(L / evenMass (N : ℝ) (2 * j + 2)), √(R / evenMass (N : ℝ) (2 * j + 2)),
      plainDifference (2 * j + 2) (2 * j + 2) w', Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_,
      hplain.1, plainDifference_gram w', ?_, ?_⟩
    · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div, htotal,
        div_self hC.ne']
    · rw [hremainder, mul_comm, sqrt_mul_split hL hC, mul_comm (evenMass _ _)]
    · refine (le_abs_self _).trans (hnorm.symm.trans_le (hbound.trans_eq ?_))
      rw [sqrt_mul_split hL hC, sqrt_mul_split hR hC,
        show evenMass (N : ℝ) (2 * j + 2) * (x ^ 2 / sharedFactor (N : ℝ) j * U (2 * j + 2) ^ 2 *
          operatorNorm H M (2 * j + 2) ^ 2) = (operatorNorm H M (2 * j + 2) * U (2 * j + 2)) ^ 2 *
            (x ^ 2 / sharedFactor (N : ℝ) j * evenMass (N : ℝ) (2 * j + 2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
  have hhalf : (2 * j + 2) / 2 - 1 = j := by omega
  have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
  have hadd : 2 * j + 2 + 2 = 2 * j + 3 + 1 := by ring
  rw [SplitComparison, hhalf, hsub, hadd]
  refine ⟨operatorNorm H M (2 * j + 2), hc0, fun ε hε hε' => ?_⟩
  rcases lt_or_ge (operatorNorm H M (2 * j + 2)) ε with hlt | hle
  · obtain ⟨s, t, r, hs, ht, hst, -, -, -, hv⟩ := key w hw hunit
    refine ⟨s, t, hs, ht, hst, ?_, hv⟩
    have : 0 ≤ operatorNorm H M (2 * j + 2) * s *
        √(sharedFactor (N : ℝ) j * evenMass (N : ℝ) (2 * j + 2)) := by positivity
    nlinarith
  obtain ⟨y, a, hy, hgt⟩ := exists_lt_mass_slice (H := H) (M := M) (m := 2 * j + 2) hε hle
  have hprod : 0 < mass (2 * (2 * j + 2)) y * mass (2 * j + 2) a := by
    by_contra h0
    have h0' := le_antisymm (not_lt.1 h0) (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    have := hc.bound y hy a
    rw [h0', mul_zero] at this
    rw [h0', mul_zero] at hgt
    linarith
  have hy0 : 0 < mass (2 * (2 * j + 2)) y := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (mass_nonneg _ _), zero_mul] at hprod
    exact lt_irrefl _ hprod
  have ha0 : 0 < mass (2 * j + 2) a := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (mass_nonneg _ _), mul_zero] at hprod
    exact lt_irrefl _ hprod
  have hβ : ((√(mass (2 * (2 * j + 2)) y))⁻¹) ^ 2 * mass (2 * (2 * j + 2)) y = 1 := by
    rw [inv_pow, Real.sq_sqrt hy0.le, inv_mul_cancel₀ hy0.ne']
  have hw' : mass (2 * (2 * j + 2)) ((((√(mass (2 * (2 * j + 2)) y))⁻¹ : ℝ) : ℂ) • y) = 1 := by
    rw [mass_smul, hβ]
  obtain ⟨s, t, r, hs, ht, hst, hr, hgram, hsqrt, hv⟩ := key _ (hy.smul _) hw'
  refine ⟨s, t, hs, ht, hst, ?_, hv⟩
  have hupper := hc.mass_slice_le (by omega) hr hgram a
  rw [hw', hsqrt, slice_real_smul, mass_smul] at hupper
  have hlt : (operatorNorm H M (2 * j + 2) - ε) ^ 2 * mass (2 * j + 2) a <
      (1 / dimension (N : ℝ) (2 * j + 2) + operatorNorm H M (2 * j + 2) *
        (s * √(sharedFactor (N : ℝ) j * evenMass (N : ℝ) (2 * j + 2)))) * mass (2 * j + 2) a := by
    refine lt_of_lt_of_le ?_ hupper
    have hβ0 : 0 < ((√(mass (2 * (2 * j + 2)) y))⁻¹) ^ 2 := by positivity
    calc (operatorNorm H M (2 * j + 2) - ε) ^ 2 * mass (2 * j + 2) a =
          ((√(mass (2 * (2 * j + 2)) y))⁻¹) ^ 2 * ((operatorNorm H M (2 * j + 2) - ε) ^ 2 *
            (mass (2 * (2 * j + 2)) y * mass (2 * j + 2) a)) := by
          linear_combination -((operatorNorm H M (2 * j + 2) - ε) ^ 2 * mass (2 * j + 2) a) * hβ
      _ < _ := by gcongr
  have := lt_of_mul_lt_mul_right hlt ha0.le
  linarith

theorem comparison_of_isExotic (hN : 5 ≤ N) (hk : 7 ≤ k) (hw : M.IsExotic k w) (hunit : mass k w = 1)
    (hlow : M.IsFreeBelow k) (φ : M.SpectralState x) {U : ℕ → ℝ} (hU : φ.HasListBound U) :
    Comparison N x U k := by
  obtain ⟨H, _, _, ι, hι⟩ := φ.exists_representation
  have hlist := hU H ι hι
  rw [Comparison]
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · rw [ite_eq_left (by simp), Nat.mul_div_cancel_left _ two_pos]
    exact evenComparison hN hι hlist (by omega) hw hunit hlow
  · rw [ite_eq_right (by simp), show (2 * m + 1) / 2 = m by omega]
    exact oddComparison hN hι hlist (by omega) hw hunit hlow

end Comparisons

end MagicUnitary

end MaxQSub.General
