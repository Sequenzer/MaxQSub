import MaxQSub.General.Pairing
import MaxQSub.General.Numeric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

namespace MaxQSub.General

section Recursion

variable {R : Type*} [Ring R] [Algebra ℝ R]

structure IsTemperleyLieb (m : ℕ) (w : ℕ → ℝ) (e : ℕ → R) : Prop where
  sq : ∀ i < m, e i * e i = w i • e i
  up : ∀ i, i + 1 < m → e i * e (i + 1) * e i = e i
  down : ∀ i, i + 1 < m → e (i + 1) * e i * e (i + 1) = e (i + 1)
  comm : ∀ i j, i + 1 < j → j < m → Commute (e i) (e j)

structure IsCoefficient (w c : ℕ → ℝ) : Prop where
  zero : c 0 * w 0 = 1
  succ : ∀ i, c (i + 1) * (w (i + 1) - c i) = 1

theorem IsTemperleyLieb.shift {m : ℕ} {w : ℕ → ℝ} {e : ℕ → R} (h : IsTemperleyLieb (m + 1) w e) :
    IsTemperleyLieb m (fun i => w (i + 1)) fun i => e (i + 1) where
  sq i hi := h.sq _ (by omega)
  up i hi := h.up _ (by omega)
  down i hi := h.down _ (by omega)
  comm i j hij hj := h.comm _ _ (by omega) (by omega)

def jonesWenzl (c : ℕ → ℝ) (e : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => jonesWenzl c e n - c n • (jonesWenzl c e n * e n * jonesWenzl c e n)

variable {m n : ℕ} {w c : ℕ → ℝ} {e : ℕ → R}

theorem commute_jonesWenzl {x : R} (h : ∀ i < n, Commute x (e i)) :
    Commute x (jonesWenzl c e n) := by
  induction n with
  | zero => exact Commute.one_right x
  | succ n ih =>
    have hf := ih fun i hi => h i (by omega)
    exact hf.sub_right (((hf.mul_right (h n (by omega))).mul_right hf).smul_right _)

theorem jonesWenzl_mul_of_kills {x : R} (h : ∀ i < n, e i * x = 0) :
    jonesWenzl c e n * x = x := by
  induction n with
  | zero => exact one_mul x
  | succ n ih =>
    have hf := ih fun i hi => h i (by omega)
    rw [jonesWenzl, sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, hf, h n (by omega), mul_zero,
      smul_zero, sub_zero]

theorem mul_jonesWenzl_eq_zero (h : IsTemperleyLieb m w e) (hc : IsCoefficient w c)
    (hn : n ≤ m) : ∀ i < n, e i * jonesWenzl c e n = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have kills := ih (by omega)
    set f := jonesWenzl c e n with hf
    have idem : f * f = f := jonesWenzl_mul_of_kills kills
    intro i hi
    obtain hi | rfl := (Nat.lt_succ_iff.1 hi).lt_or_eq
    · rw [jonesWenzl, ← hf, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, kills i hi]
      simp
    · suffices key : c i • (e i * f * e i * f) = e i * f by
        rw [jonesWenzl, ← hf, mul_sub, mul_smul_comm, ← mul_assoc, ← mul_assoc, key, sub_self]
      obtain _ | i := i
      · simp only [hf, jonesWenzl, mul_one]
        rw [h.sq 0 (by omega), smul_smul, hc.zero, one_smul]
      · set g := jonesWenzl c e i with hg
        have hfg : f = g - c i • (g * e i * g) := rfl
        have comm : e (i + 1) * g = g * e (i + 1) :=
          (commute_jonesWenzl fun j hj => (h.comm j (i + 1) (by omega) (by omega)).symm).eq
        have gf : g * f = f := jonesWenzl_mul_of_kills fun j hj => kills j (by omega)
        have gg : g * (g * f) = f := by rw [gf, gf]
        have first : e (i + 1) * g * e (i + 1) * f = w (i + 1) • (e (i + 1) * f) := by
          rw [comm, mul_assoc g, h.sq _ (by omega), mul_smul_comm, smul_mul_assoc, ← comm,
            mul_assoc, gf]
        have second : e (i + 1) * (g * e i * g) * e (i + 1) * f = e (i + 1) * f := by
          calc e (i + 1) * (g * e i * g) * e (i + 1) * f
              = (e (i + 1) * g) * e i * (g * e (i + 1)) * f := by simp only [mul_assoc]
            _ = g * e (i + 1) * e i * (e (i + 1) * g) * f := by rw [comm]
            _ = g * (e (i + 1) * e i * e (i + 1)) * (g * f) := by simp only [mul_assoc]
            _ = e (i + 1) * f := by
                rw [h.down i (by omega), ← comm, mul_assoc, gg]
        calc c (i + 1) • (e (i + 1) * f * e (i + 1) * f)
            = c (i + 1) • (e (i + 1) * g * e (i + 1) * f -
                c i • (e (i + 1) * (g * e i * g) * e (i + 1) * f)) := by
              conv_lhs => rw [show e (i + 1) * f = e (i + 1) * (g - c i • (g * e i * g)) from rfl]
              rw [mul_sub, sub_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
          _ = (c (i + 1) * (w (i + 1) - c i)) • (e (i + 1) * f) := by
              rw [first, second, ← sub_smul, smul_smul]
          _ = e (i + 1) * f := by rw [hc.succ, one_smul]

theorem jonesWenzl_mul_self (h : IsTemperleyLieb m w e) (hc : IsCoefficient w c) (hn : n ≤ m) :
    jonesWenzl c e n * jonesWenzl c e n = jonesWenzl c e n :=
  jonesWenzl_mul_of_kills (mul_jonesWenzl_eq_zero h hc hn)

theorem trace_jonesWenzl_succ (h : IsTemperleyLieb m w e) (hc : IsCoefficient w c) (hn : n < m)
    (τ : R →ₗ[ℝ] ℂ) (cyclic : ∀ x y, τ (x * y) = τ (y * x)) {μ : ℝ}
    (markov : τ (jonesWenzl c e n * e n) = μ * τ (jonesWenzl c e n)) :
    τ (jonesWenzl c e (n + 1)) = (1 - c n * μ : ℝ) * τ (jonesWenzl c e n) := by
  rw [jonesWenzl, map_sub, map_smul, cyclic, ← mul_assoc, jonesWenzl_mul_self h hc hn.le, markov]
  simp [Complex.real_smul]
  ring

variable [StarRing R] [StarModule ℝ R]

theorem star_jonesWenzl (he : ∀ i < n, star (e i) = e i) :
    star (jonesWenzl c e n) = jonesWenzl c e n := by
  induction n with
  | zero => exact star_one R
  | succ n ih =>
    simp [jonesWenzl, ih fun i hi => he i (by omega), he n (by omega), mul_assoc]

end Recursion

section Letters

open Matrix Function

variable {N r : ℕ}

abbrev LetterMatrix (N r : ℕ) := Matrix (Fin r → Fin N) (Fin r → Fin N) ℂ

def forget (x : Fin r) : LetterMatrix N r := fun I K => if ∃ a, update I x a = K then 1 else 0

def same (x y : Fin r) : LetterMatrix N r := diagonal fun I => if I x = I y then 1 else 0

def letterIs (x : Fin r) (a : Fin N) : LetterMatrix N r :=
  diagonal fun I => if I x = a then 1 else 0

theorem forget_eq_sum (x : Fin r) (I K : Fin r → Fin N) :
    forget x I K = ∑ a, if update I x a = K then (1 : ℂ) else 0 := by
  by_cases h : ∃ a, update I x a = K
  · obtain ⟨a, ha⟩ := h
    rw [forget, ite_eq_left ⟨a, ha⟩, Finset.sum_eq_single a]
    · simp [ha]
    · rintro b - hb
      exact ite_eq_right fun h => hb (update_injective I x (h.trans ha.symm))
    · simp
  · rw [forget, ite_eq_right h, Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => h ⟨a, ha⟩]

theorem forget_mul_apply (x : Fin r) (A : LetterMatrix N r) (I K : Fin r → Fin N) :
    (forget x * A : LetterMatrix N r) I K = ∑ a, A (update I x a) K := by
  refine (Matrix.mul_apply ..).trans ?_
  simp only [forget_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem forget_update (x : Fin r) (a : Fin N) (I K : Fin r → Fin N) :
    forget x (update I x a) K = forget x I K := by simp [forget]

theorem transpose_forget (x : Fin r) : (forget x : LetterMatrix N r)ᵀ = forget x := by
  ext I K
  have key : ∀ I K : Fin r → Fin N, (∃ a, update I x a = K) → ∃ a, update K x a = I := by
    rintro I _ ⟨a, rfl⟩
    exact ⟨I x, by simp⟩
  simp only [transpose_apply, forget, (⟨key K I, key I K⟩ : (∃ a, update K x a = I) ↔ _)]

theorem forget_mul_forget (x : Fin r) : (forget x * forget x : LetterMatrix N r) = (N : ℝ) • forget x := by
  ext I K
  simp [forget_mul_apply, forget_update]

theorem commute_forget {x y : Fin r} (h : x ≠ y) :
    Commute (forget x : LetterMatrix N r) (forget y) := by
  ext I K
  simp only [forget_mul_apply, forget_eq_sum]
  rw [Finset.sum_comm]
  simp only [update_comm h]

theorem commute_forget_diagonal {x : Fin r} {g : (Fin r → Fin N) → ℂ}
    (h : ∀ I a, g (update I x a) = g I) : Commute (forget x) (diagonal g) := by
  ext I K
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases hK : ∃ a, update I x a = K
  · obtain ⟨a, rfl⟩ := hK
    rw [h]
  · simp [forget, hK]

theorem forget_mul_same_mul_forget {x y z : Fin r} (h : y = x ∧ z ≠ x ∨ z = x ∧ y ≠ x) :
    (forget x * same y z * forget x : LetterMatrix N r) = forget x := by
  ext I K
  rw [mul_assoc, forget_mul_apply]
  simp only [same, diagonal_mul, forget_update]
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := h <;> simp [h]

theorem same_mul_self (x y : Fin r) : (same x y * same x y : LetterMatrix N r) = same x y := by
  simp [same]

theorem same_mul_forget_mul_same {x y z : Fin r} (h : y = x ∧ z ≠ x ∨ z = x ∧ y ≠ x) :
    (same y z * forget x * same y z : LetterMatrix N r) = same y z := by
  ext I K
  rw [same, mul_diagonal, diagonal_mul, diagonal_apply, forget]
  by_cases hIK : I = K
  · subst hIK
    simp
  · rw [ite_eq_right hIK]
    by_cases hK : ∃ a, update I x a = K
    · obtain ⟨a, rfl⟩ := hK
      obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ := h <;> simp [h] <;> intro h₁ h₂
      · exact hIK (by rw [h₁, ← h₂, update_eq_self])
      · exact hIK (by rw [← h₁, h₂, update_eq_self])
    · simp [hK]

theorem sum_letterIs (x : Fin r) : ∑ a, (letterIs x a : LetterMatrix N r) = 1 := by
  ext I K
  by_cases h : I = K
  · subst h
    simp [letterIs]
  · simp [letterIs, h]

theorem letterIs_mul_forget_mul_letterIs (x : Fin r) (a : Fin N) :
    (letterIs x a * forget x * letterIs x a : LetterMatrix N r) = letterIs x a := by
  ext I K
  rw [letterIs, mul_diagonal, diagonal_mul, diagonal_apply, forget]
  by_cases hIK : I = K
  · subst hIK
    simp
  · rw [ite_eq_right hIK]
    by_cases hK : ∃ a, update I x a = K
    · obtain ⟨b, rfl⟩ := hK
      simp only [update_self]
      by_cases h₁ : I x = a <;> by_cases h₂ : b = a <;> simp [h₁, h₂]
      exact hIK (by rw [h₂, ← h₁, update_eq_self])
    · simp [hK]

theorem trace_mul_forget {x : Fin r} {A : LetterMatrix N r} (h : ∀ a, Commute A (letterIs x a)) :
    trace (A * forget x) = trace A := by
  have idem : ∀ a, (letterIs x a * letterIs x a : LetterMatrix N r) = letterIs x a := by
    simp [letterIs]
  calc trace (A * forget x)
      = ∑ a, trace (letterIs x a * (A * forget x)) := by
        rw [← trace_sum, ← Finset.sum_mul, sum_letterIs, one_mul]
    _ = ∑ a, trace (letterIs x a * A) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        calc trace (letterIs x a * (A * forget x))
            = trace (A * (letterIs x a * forget x)) := by
              rw [← mul_assoc, ← (h a).eq, mul_assoc]
          _ = trace (A * letterIs x a * (letterIs x a * forget x)) := by
              rw [mul_assoc, ← mul_assoc (letterIs x a) (letterIs x a), idem]
          _ = trace (A * (letterIs x a * forget x * letterIs x a)) := by
              rw [(h a).eq, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
          _ = trace (letterIs x a * A) := by
              rw [letterIs_mul_forget_mul_letterIs, trace_mul_comm]
    _ = trace A := by rw [← trace_sum, ← Finset.sum_mul, sum_letterIs, one_mul]

theorem trace_mul_same {x y : Fin r} (hxy : x ≠ y) {A : LetterMatrix N r} (hN : N ≠ 0)
    (h : ∀ a, Commute A (letterIs y a)) (hA : Commute A (forget y)) :
    trace (A * same x y) = (N : ℂ)⁻¹ * trace A := by
  have hdiag : ∀ a, Commute (same x y : LetterMatrix N r) (letterIs y a) := fun a =>
    commute_diagonal _ _
  have key : trace A = N * trace (A * same x y) := by
    calc trace A = trace (A * (forget y * same x y * forget y)) := by
          rw [forget_mul_same_mul_forget (.inr ⟨rfl, hxy⟩), trace_mul_forget h]
      _ = trace (forget y * A * (forget y * same x y)) := by
          rw [mul_assoc (forget y) A, trace_mul_comm (forget y)]; simp only [mul_assoc]
      _ = trace (A * (forget y * forget y) * same x y) := by
          rw [← hA.eq]; simp only [mul_assoc]
      _ = N * trace (A * forget y * same x y) := by
          rw [forget_mul_forget]; simp [trace_smul]
      _ = N * trace (same x y * A * forget y) := by
          rw [trace_mul_comm (A * forget y), mul_assoc]
      _ = N * trace (A * same x y) := by
          rw [trace_mul_forget fun a => (hdiag a).mul_left (h a), trace_mul_comm]
  rw [key, inv_mul_cancel_left₀ (by exact_mod_cast hN)]

end Letters

section Projection

open Matrix Function

variable {N r : ℕ}

def generator (N r i : ℕ) : LetterMatrix N r :=
  if h : i / 2 + i % 2 < r then
    if i % 2 = 0 then forget ⟨i / 2, by omega⟩ else same ⟨i / 2, by omega⟩ ⟨i / 2 + i % 2, h⟩
  else 0

theorem generator_even {x : ℕ} (h : x < r) : generator N r (2 * x) = forget ⟨x, h⟩ := by
  simp [generator, h]

theorem generator_odd {x : ℕ} (h : x + 1 < r) :
    generator N r (2 * x + 1) = same ⟨x, by omega⟩ ⟨x + 1, h⟩ := by
  have h₁ : (2 * x + 1) / 2 = x := by omega
  have h₂ : (2 * x + 1) % 2 = 1 := by omega
  simp [generator, h₁, h₂, h]

def weight (N : ℕ) (i : ℕ) : ℝ := if i % 2 = 0 then N else 1

theorem isTemperleyLieb_generator : IsTemperleyLieb (2 * r - 1) (weight N) (generator N r) where
  sq i hi := by
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · rw [generator_even (by omega), forget_mul_forget]
      simp [weight]
    · rw [generator_odd (by omega), same_mul_self]
      simp [weight, Nat.add_mod]
  up i hi := by
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · rw [generator_even (by omega), generator_odd (by omega),
        forget_mul_same_mul_forget (.inl ⟨rfl, by simp⟩)]
    · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, generator_even (by omega),
        generator_odd (by omega), same_mul_forget_mul_same (.inr ⟨rfl, by simp⟩)]
  down i hi := by
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · rw [generator_even (by omega), generator_odd (by omega),
        same_mul_forget_mul_same (.inl ⟨rfl, by simp⟩)]
    · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, generator_even (by omega),
        generator_odd (by omega), forget_mul_same_mul_forget (.inr ⟨rfl, by simp⟩)]
  comm i j hij hj := by
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨y, rfl | rfl⟩ := j.even_or_odd'
    · rw [generator_even (by omega), generator_even (by omega)]
      exact commute_forget (by simp; omega)
    · rw [generator_even (by omega), generator_odd (by omega)]
      refine commute_forget_diagonal fun I a => ?_
      rw [update_of_ne (by simp; omega), update_of_ne (by simp; omega)]
    · rw [generator_odd (by omega), generator_even (by omega)]
      refine (commute_forget_diagonal fun I a => ?_).symm
      rw [update_of_ne (by simp; omega), update_of_ne (by simp; omega)]
    · rw [generator_odd (by omega), generator_odd (by omega)]
      exact commute_diagonal _ _

theorem commute_generator_letterIs {i : ℕ} (hi : i < 2 * r - 1) {x : Fin r} (hx : i ≠ 2 * x)
    (a : Fin N) : Commute (generator N r i) (letterIs x a) := by
  obtain ⟨y, rfl | rfl⟩ := i.even_or_odd'
  · rw [generator_even (by omega)]
    refine commute_forget_diagonal fun I b => ?_
    rw [update_of_ne fun h => hx (by rw [h])]
  · rw [generator_odd (by omega)]
    exact commute_diagonal _ _

theorem transpose_generator (i : ℕ) : (generator N r i)ᵀ = generator N r i := by
  unfold generator
  split_ifs
  · exact transpose_forget _
  · exact diagonal_transpose _
  · exact transpose_zero

theorem star_generator (i : ℕ) : star (generator N r i) = generator N r i := by
  have hforget : ∀ x : Fin r, star (forget x : LetterMatrix N r) = forget x := fun x => by
    conv_rhs => rw [← transpose_forget]
    ext I K
    simp [star_apply, forget, apply_ite]
  unfold generator
  split_ifs
  · exact hforget _
  · ext I K
    simp only [star_apply, same, diagonal_apply, eq_comm (a := K)]
    split_ifs with h <;> simp_all
  · simp

noncomputable def coefficient (N : ℕ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then dimension (N : ℝ) (i / 2) / (N * endedDimension (N : ℝ) (i / 2))
  else N * endedDimension (N : ℝ) (i / 2) / dimension (N : ℝ) (i / 2 + 1)

theorem coefficient_even (N x : ℕ) :
    coefficient N (2 * x) = dimension (N : ℝ) x / (N * endedDimension (N : ℝ) x) := by simp [coefficient]

theorem coefficient_odd (N x : ℕ) :
    coefficient N (2 * x + 1) = N * endedDimension (N : ℝ) x / dimension (N : ℝ) (x + 1) := by
  have h₁ : (2 * x + 1) / 2 = x := by omega
  have h₂ : (2 * x + 1) % 2 = 1 := by omega
  simp [coefficient, h₁, h₂]

theorem dimension_eq_mul_sub (y : ℝ) (i : ℕ) :
    dimension y (i + 1) = y * endedDimension y i - dimension y i := by
  cases i with
  | zero => norm_num [dimension, endedDimension]
  | succ i =>
    rw [dimension_eq_add, dimension_eq_add, endedDimension_succ_succ]
    ring

theorem isCoefficient (hN : 4 ≤ N) : IsCoefficient (weight N) (coefficient N) where
  zero := by
    have : (N : ℝ) ≠ 0 := by positivity
    simp [coefficient, weight, dimension, endedDimension, this]
  succ i := by
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N := by linarith
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · have hd := dimension_pos hN' (x + 1)
      have hl := endedDimension_pos hN' x
      rw [coefficient_even, coefficient_odd]
      simp only [weight, show (2 * x + 1) % 2 = 1 by omega]
      field_simp
      norm_num
      rw [dimension_eq_mul_sub]
    · have hd := dimension_pos hN' (x + 1)
      have hl := endedDimension_pos hN' (x + 1)
      rw [show 2 * x + 1 + 1 = 2 * (x + 1) by ring, coefficient_even, coefficient_odd]
      simp only [weight, show 2 * (x + 1) % 2 = 0 by omega]
      field_simp
      norm_num
      rw [dimension_eq_add]
      ring

noncomputable def partialProjection (N r n : ℕ) : LetterMatrix N r :=
  jonesWenzl (coefficient N) (generator N r) n

noncomputable def partialTrace (N : ℕ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then endedDimension (N : ℝ) (n / 2) / N ^ (n / 2)
  else dimension (N : ℝ) (n / 2 + 1) / N ^ (n / 2 + 1)

theorem commute_partialProjection_letterIs {n x : ℕ} (hx : x < r) (hn : n ≤ 2 * r - 1)
    (hnx : n ≤ 2 * x) (a : Fin N) : Commute (partialProjection N r n) (letterIs ⟨x, hx⟩ a) :=
  (commute_jonesWenzl fun i hi =>
    (commute_generator_letterIs (by omega) (by simp; omega) a).symm).symm

noncomputable def markovFactor (N : ℕ) (i : ℕ) : ℝ := if i % 2 = 0 then 1 else (N : ℝ)⁻¹

theorem trace_mul_generator (hN : N ≠ 0) {i : ℕ} (hi : i < 2 * r - 1) {A : LetterMatrix N r}
    (hletter : ∀ x : Fin r, i ≤ 2 * x → ∀ a, Commute A (letterIs x a))
    (hforget : ∀ x : Fin r, i < 2 * x → Commute A (forget x)) :
    trace (A * generator N r i) = markovFactor N i * trace A := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [generator_even (by omega), trace_mul_forget (hletter _ le_rfl)]
    simp [markovFactor]
  · rw [generator_odd (by omega), trace_mul_same (by simp) hN (hletter _ (by simp))
      (hforget _ (by simp; omega))]
    simp [markovFactor, Nat.add_mod]

theorem partialTrace_succ (hN : 4 ≤ N) (n : ℕ) :
    (1 - coefficient N n * markovFactor N n) * partialTrace N n = partialTrace N (n + 1) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  obtain ⟨x, rfl | rfl⟩ := n.even_or_odd'
  · have hl := endedDimension_pos hN' x
    have h₁ : (2 * x + 1) / 2 = x := by omega
    have h₂ : (2 * x + 1) % 2 = 1 := by omega
    simp only [partialTrace, markovFactor, coefficient_even, h₁, h₂, Nat.mul_mod_right, ite_true,
      one_ne_zero, ite_false, Nat.mul_div_cancel_left x two_pos]
    rw [dimension_eq_mul_sub]
    field_simp
    ring
  · have hd := dimension_pos hN' (x + 1)
    have h₁ : (2 * x + 1) / 2 = x := by omega
    have h₂ : (2 * x + 1) % 2 = 1 := by omega
    have h₃ : (2 * x + 1 + 1) / 2 = x + 1 := by omega
    have h₄ : (2 * x + 1 + 1) % 2 = 0 := by omega
    simp only [partialTrace, markovFactor, coefficient_odd, h₁, h₂, h₃, h₄, ite_true, one_ne_zero,
      ite_false]
    field_simp
    rw [dimension_eq_add]
    ring

theorem trace_jonesWenzl_generator (hN : 4 ≤ N) {a n : ℕ} {w c : ℕ → ℝ} (hn : n + a ≤ 2 * r - 1)
    (hTL : IsTemperleyLieb (2 * r - 1 - a) w fun i => generator N r (i + a))
    (hc : IsCoefficient w c)
    (hratio : ∀ i, c i * markovFactor N (i + a) = coefficient N i * markovFactor N i) :
    trace (jonesWenzl c (fun i => generator N r (i + a)) n) = N ^ r * partialTrace N n := by
  induction n with
  | zero => simp [jonesWenzl, partialTrace, endedDimension]
  | succ n ih =>
    have markov : trace (jonesWenzl c (fun i => generator N r (i + a)) n * generator N r (n + a)) =
        markovFactor N (n + a) * trace (jonesWenzl c (fun i => generator N r (i + a)) n) :=
      trace_mul_generator (by omega) (by omega)
        (fun x hx b => (commute_jonesWenzl fun i hi =>
          (commute_generator_letterIs (by omega) (by omega) b).symm).symm)
        fun x hx => (commute_jonesWenzl fun i hi => by
          rw [← generator_even x.isLt]
          exact (isTemperleyLieb_generator.comm _ _ (by omega) (by omega)).symm).symm
    have step := trace_jonesWenzl_succ hTL hc (n := n) (by omega)
      (traceLinearMap (Fin r → Fin N) ℝ ℂ) (fun x y => trace_mul_comm x y) markov
    simp only [traceLinearMap_apply] at step
    rw [step, ih (by omega), hratio, mul_left_comm, ← Complex.ofReal_mul, partialTrace_succ hN]

theorem trace_partialProjection (hN : 4 ≤ N) {n : ℕ} (hn : n ≤ 2 * r - 1) :
    trace (partialProjection N r n) = N ^ r * partialTrace N n :=
  trace_jonesWenzl_generator (a := 0) hN hn isTemperleyLieb_generator (isCoefficient hN) fun _ => rfl

theorem star_partialProjection (n : ℕ) : star (partialProjection N r n) = partialProjection N r n :=
  star_jonesWenzl fun i _ => star_generator i

theorem generator_mul_partialProjection (hN : 4 ≤ N) {n i : ℕ} (hn : n ≤ 2 * r - 1) (hi : i < n) :
    generator N r i * partialProjection N r n = 0 :=
  mul_jonesWenzl_eq_zero isTemperleyLieb_generator (isCoefficient hN) hn i hi

theorem partialProjection_mul_self (hN : 4 ≤ N) {n : ℕ} (hn : n ≤ 2 * r - 1) :
    partialProjection N r n * partialProjection N r n = partialProjection N r n :=
  jonesWenzl_mul_self isTemperleyLieb_generator (isCoefficient hN) hn

theorem partialProjection_mul {n : ℕ} {A : LetterMatrix N r}
    (h : ∀ i < n, generator N r i * A = 0) : partialProjection N r n * A = A :=
  jonesWenzl_mul_of_kills h

theorem trace_projection (hN : 4 ≤ N) (r : ℕ) :
    trace (partialProjection N r (2 * r - 1)) = dimension (N : ℝ) r := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [trace_partialProjection hN le_rfl]
  obtain _ | r := r
  · simp [partialTrace, dimension, endedDimension]
  · have h₁ : (2 * (r + 1) - 1) / 2 = r := by omega
    have h₂ : (2 * (r + 1) - 1) % 2 = 1 := by omega
    norm_cast
    simp only [partialTrace, h₁, h₂, one_ne_zero, ite_false]
    push_cast
    field_simp

theorem trace_endedProjection (hN : 4 ≤ N) (r : ℕ) :
    trace (partialProjection N (r + 1) (2 * r)) = (N * endedDimension (N : ℝ) r : ℝ) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [trace_partialProjection hN (by omega)]
  norm_cast
  simp only [partialTrace, Nat.mul_mod_right, Nat.mul_div_cancel_left r two_pos, ite_true]
  push_cast
  field_simp
  ring

noncomputable def innerCoefficient (N i : ℕ) : ℝ :=
  coefficient N i * if i % 2 = 0 then (N : ℝ) else (N : ℝ)⁻¹

theorem isCoefficient_inner (hN : 4 ≤ N) :
    IsCoefficient (fun i => weight N (i + 1)) (innerCoefficient N) := by
  have hpos : (N : ℝ) ≠ 0 := by positivity
  have h := isCoefficient hN
  refine ⟨?_, fun i => ?_⟩
  · simpa [innerCoefficient, weight] using h.zero
  · rw [← h.succ i]
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · simp only [innerCoefficient, weight, show 2 * x % 2 = 0 by omega,
        show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1 + 1) % 2 = 0 by omega]
      simp
      field_simp
    · simp only [innerCoefficient, weight, show (2 * x + 1) % 2 = 1 by omega,
        show (2 * x + 1 + 1) % 2 = 0 by omega, show (2 * x + 1 + 1 + 1) % 2 = 1 by omega]
      simp
      field_simp

theorem isTemperleyLieb_inner :
    IsTemperleyLieb (2 * r + 2) (fun i => weight N (i + 1)) fun i => generator N (r + 2) (i + 1) := by
  have h := isTemperleyLieb_generator (N := N) (r := r + 2)
  rw [show 2 * (r + 2) - 1 = 2 * r + 2 + 1 by omega] at h
  exact h.shift

noncomputable def innerProjection (N r : ℕ) : LetterMatrix N (r + 2) :=
  jonesWenzl (innerCoefficient N) (fun i => generator N (r + 2) (i + 1)) (2 * r + 1)

theorem trace_innerProjection (hN : 4 ≤ N) (r : ℕ) :
    trace (innerProjection N r) = (N * dimension (N : ℝ) (r + 1) : ℝ) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [innerProjection, trace_jonesWenzl_generator hN (by omega) isTemperleyLieb_inner
    (isCoefficient_inner hN) fun i => ?_]
  · have h₁ : (2 * r + 1) / 2 = r := by omega
    have h₂ : (2 * r + 1) % 2 = 1 := by omega
    norm_cast
    simp only [partialTrace, h₁, h₂, one_ne_zero, ite_false]
    push_cast
    field_simp
    ring
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · simp [innerCoefficient, markovFactor, h, Nat.add_mod]
      field_simp
    · simp [innerCoefficient, markovFactor, h, Nat.add_mod]

theorem star_innerProjection : star (innerProjection N r) = innerProjection N r :=
  star_jonesWenzl fun _ _ => star_generator _

theorem innerProjection_mul_self (hN : 4 ≤ N) :
    innerProjection N r * innerProjection N r = innerProjection N r :=
  jonesWenzl_mul_self isTemperleyLieb_inner (isCoefficient_inner hN) (by omega)

theorem generator_mul_innerProjection (hN : 4 ≤ N) {i : ℕ} (hi : i < 2 * r + 1) :
    generator N (r + 2) (i + 1) * innerProjection N r = 0 :=
  mul_jonesWenzl_eq_zero isTemperleyLieb_inner (isCoefficient_inner hN) (by omega) i hi

theorem innerProjection_mul {A : LetterMatrix N (r + 2)}
    (h : ∀ i < 2 * r + 1, generator N (r + 2) (i + 1) * A = 0) : innerProjection N r * A = A :=
  jonesWenzl_mul_of_kills h

theorem commute_innerProjection_letterIs {x : Fin (r + 2)} (hx : x = 0 ∨ x = Fin.last (r + 1))
    (a : Fin N) : Commute (innerProjection N r) (letterIs x a) :=
  (commute_jonesWenzl fun i hi => (commute_generator_letterIs (by omega) (by
    rcases hx with rfl | rfl <;> simp; omega) a).symm).symm

end Projection

end MaxQSub.General
