import MaxQSub.General.Split

namespace MaxQSub.General

variable {N k n i : ℕ} {f z : Word N → ℂ}

theorem pair_raise (hi : i < 2 * n + 1) (f z : Word N → ℂ) :
    pair (n + 1) (raise i f) z = pair n f (lower i z) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [raise_even, lower_even, pair_comm, pair_single (by omega), pair_comm]
  · rw [raise_odd, lower_odd, pair_comm, pair_dup (by omega), pair_comm]

namespace IsNoncrossing

theorem raise (hi : i < 2 * k + 1) (h : IsNoncrossing k f) :
    IsNoncrossing (k + 1) (General.raise i f) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using h.single (by omega)
  · simpa using h.dup (by omega)

theorem lower (hi : i < 2 * k + 1) (h : IsNoncrossing (k + 1) f) :
    IsNoncrossing k (General.lower i f) := by
  obtain ⟨T, hT, hf⟩ := h.isFree
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · refine isNoncrossing_iff.2 ⟨_, hT.cap (x := x) (by omega), fun I hI => ?_⟩
    rw [lower_even, cap_congr (by omega) hf hI]
    exact (map_cap (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) x T I).symm
  · refine isNoncrossing_iff.2 ⟨_, hT.merge (x := x) (by omega), fun I hI => ?_⟩
    rw [lower_odd, merge_congr (by omega) hf hI]
    exact (map_merge (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) x T I).symm

theorem rotate (h : IsNoncrossing k f) : IsNoncrossing k (MagicUnitary.rotate f) := by
  induction h with
  | unit => exact unit
  | zero => exact zero
  | @single k x g hx hg ih =>
    rcases hx.lt_or_eq with h | rfl
    · refine (ih.single (x := x + 1) (by omega)).congr fun L hL => ?_
      obtain ⟨i, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
      simp only [List.length_cons] at hL
      rw [MagicUnitary.rotate, List.rotate_cons_succ, List.rotate_zero,
        single_prefix _ (by omega), single_cons]
      congr 1
      funext J
      simp [MagicUnitary.rotate]
    · refine (hg.single (x := 0) (by omega)).congr fun L hL => ?_
      obtain ⟨i, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
      obtain rfl : I.length = x := by simpa using hL
      have := single_append g I [] i
      simpa [MagicUnitary.rotate] using this
  | @dup k x g hx hg ih =>
    rcases (show x + 1 ≤ k by omega).lt_or_eq with h | rfl
    · refine (ih.dup (x := x + 1) (by omega)).congr fun L hL => ?_
      obtain ⟨i, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
      simp only [List.length_cons] at hL
      rw [MagicUnitary.rotate, List.rotate_cons_succ, List.rotate_zero,
        dup_prefix _ (by omega), dup_cons]
      congr 1
      funext J
      simp [MagicUnitary.rotate]
    · refine (ih.cyclicDup (by omega)).congr fun L hL => ?_
      obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
      have := dup_append g I [] j i
      rw [hI] at this
      rw [cyclicDup_ends]
      simp only [MagicUnitary.rotate, List.rotate_cons_succ, List.rotate_zero, List.append_assoc,
        List.singleton_append, this]
      split_ifs with hij
      · rw [hij]
      · rfl
  | add _ _ h h' => exact h.add h'
  | smul c _ h => exact h.smul c
  | congr _ h ih => exact ih.congr fun I hI => h _ (by simpa using hI)

theorem reverse (h : IsNoncrossing k f) : IsNoncrossing k fun I => f I.reverse := by
  induction h with
  | unit => exact unit
  | zero => exact zero
  | @single k x g hx hg ih =>
    refine (ih.single (x := k - x) (by omega)).congr fun L hL => ?_
    obtain ⟨P, a, Q, rfl, hP⟩ : ∃ (P : Word N) (a : Fin N) (Q : Word N), L = P ++ a :: Q ∧
        P.length = k - x := ⟨L.take (k - x), L[k - x], L.drop (k - x + 1), by simp, by simp; omega⟩
    have hQ : Q.reverse.length = x := by simp at hL ⊢; omega
    have h₁ := single_append g Q.reverse P.reverse a
    have h₂ := single_append (fun I => g I.reverse) P Q a
    rw [hQ] at h₁
    rw [hP] at h₂
    simpa [h₂] using h₁
  | @dup k x g hx hg ih =>
    refine (ih.dup (x := k - 1 - x) (by omega)).congr fun L hL => ?_
    obtain ⟨P, a, b, Q, rfl, hP⟩ : ∃ (P : Word N) (a b : Fin N) (Q : Word N),
        L = P ++ a :: b :: Q ∧ P.length = k - 1 - x :=
      ⟨L.take (k - 1 - x), L[k - 1 - x], L[k - 1 - x + 1], L.drop (k - 1 - x + 1 + 1),
        by simp, by simp; omega⟩
    have hQ : Q.reverse.length = x := by simp at hL ⊢; omega
    have h₁ := dup_append g Q.reverse P.reverse b a
    have h₂ := dup_append (fun I => g I.reverse) P Q a b
    rw [hQ] at h₁
    rw [hP] at h₂
    rw [h₂]
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append, h₁, eq_comm (a := b)]
    split_ifs with hab
    · rw [hab]
    · rfl
  | add _ _ h h' => exact h.add h'
  | smul c _ h => exact h.smul c
  | congr _ h ih => exact ih.congr fun I hI => h _ (by simpa using hI)

theorem pair_eq_zero_of_cut {m : ℕ} {Z : Word N → ℂ} (h : IsNoncrossing m Z) : m ≠ 0 →
    ∀ c, c + 1 ≠ m → ∀ X : Word N → ℂ,
      (∀ i < 2 * m - 1, i ≠ c → ∀ I, I.length + 1 = m → General.lower i X I = 0) →
      pair m X Z = 0 := by
  have step : ∀ {m i : ℕ} {Z : Word N → ℂ}, i < 2 * m + 1 → (m ≠ 0 → ∀ c, c + 1 ≠ m →
      ∀ X : Word N → ℂ, (∀ i < 2 * m - 1, i ≠ c → ∀ I, I.length + 1 = m →
        General.lower i X I = 0) → pair m X Z = 0) →
      ∀ c, c + 1 ≠ m + 1 → ∀ X : Word N → ℂ,
        (∀ i < 2 * (m + 1) - 1, i ≠ c → ∀ I, I.length + 1 = m + 1 → General.lower i X I = 0) →
        pair m (General.lower i X) Z = 0 := by
    intro m i Z hi ih c hc X hX
    rcases eq_or_ne i c with rfl | hic
    · refine ih (by omega) (if i = 0 then m else i - 1) (by split_ifs <;> omega) _
        fun j hj hji I hI => ?_
      replace hji : i ≠ 0 → j ≠ i - 1 := fun h => by rwa [ite_eq_right h] at hji
      obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rcases Nat.lt_or_ge j i with h | h
      · obtain ⟨i, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
        rw [lower_lower (by omega)]
        exact lower_eq_zero (m := m) (by omega)
          (fun J hJ => hX j (by omega) (by omega) J (by omega)) (by omega)
      · rw [← lower_lower h]
        exact lower_eq_zero (m := m) (by omega)
          (fun J hJ => hX (j + 2) (by omega) (by omega) J (by omega)) (by omega)
    · rw [← pair_zero_left m Z]
      exact pair_congr (fun I hI => hX i (by omega) hic I (by omega)) fun _ _ => rfl
  induction h with
  | unit => exact fun h => absurd rfl h
  | zero => exact fun _ _ _ X _ => by simp [pair]
  | @single m x z hx _ ih =>
    intro _ c hc X hX
    simpa only [pair_single hx, lower_even] using step (i := 2 * x) (by omega) ih c hc X hX
  | @dup m x z hx _ ih =>
    intro _ c hc X hX
    simpa only [pair_dup hx, lower_odd] using step (i := 2 * x + 1) (by omega) ih c hc X hX
  | add _ _ h h' =>
    intro hm c hc X hX
    have := congrArg₂ (· + ·) (h hm c hc X hX) (h' hm c hc X hX)
    simpa [pair, mul_add, Finset.sum_add_distrib] using this
  | smul a _ h =>
    intro hm c hc X hX
    have := congrArg (a * ·) (h hm c hc X hX)
    simpa [pair, Finset.mul_sum, mul_left_comm] using this
  | congr _ hz h =>
    intro hm c hc X hX
    exact (pair_congr (fun _ _ => rfl) hz).trans (h hm c hc X hX)

end IsNoncrossing

theorem pair_star_self (n : ℕ) (z : Word N → ℂ) :
    pair n (fun I => star (z I)) z = (mass n z : ℂ) := by
  rw [pair, mass, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun I _ => by
    rw [Complex.ofReal_pow]
    exact Complex.conj_mul' _

theorem eq_zero_of_mass_eq_zero {H : Type*} [NormedAddCommGroup H] {c : Word N → H}
    (h : mass n c = 0) {I : Word N} (hI : I.length = n) : c I = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h I (mem_words.2 hI)
  simpa using this

theorem sum_words_rotate {E : Type*} [AddCommMonoid E] (m : ℕ) (g : Word N → E) :
    ∑ I ∈ words N n, g (I.rotate m) = ∑ I ∈ words N n, g I :=
  Finset.sum_nbij' (·.rotate m) (·.rotate (n - m % n)) (by simp [mem_words]) (by simp [mem_words])
    (fun I hI => by
      rw [mem_words] at hI
      subst hI
      rcases I.length.eq_zero_or_pos with h | h
      · simp [List.length_eq_zero_iff.1 h]
      · rw [List.rotate_rotate, ← List.rotate_mod, show (m + (I.length - m % I.length)) % I.length = 0
          from ?_, List.rotate_zero]
        have := Nat.mod_lt m h
        rw [← Nat.mod_add_mod, show m % I.length + (I.length - m % I.length) = I.length by omega,
          Nat.mod_self])
    (fun I hI => by
      rw [mem_words] at hI
      subst hI
      rcases I.length.eq_zero_or_pos with h | h
      · simp [List.length_eq_zero_iff.1 h]
      · rw [List.rotate_rotate, ← List.rotate_mod, show (I.length - m % I.length + m) % I.length = 0
          from ?_, List.rotate_zero]
        have := Nat.mod_lt m h
        rw [← Nat.add_mod_mod, show I.length - m % I.length + m % I.length = I.length by omega,
          Nat.mod_self])
    fun _ _ => rfl

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A]

structure IsExotic (M : MagicUnitary N A) (n : ℕ) (z : Word N → ℂ) : Prop where
  fixed : M.IsFixed n z
  orth : ∀ f, IsNoncrossing n f → pair n f z = 0

namespace IsExotic

variable {M : MagicUnitary N A} {w : Word N → ℂ}

theorem smul (c : ℂ) (h : M.IsExotic n z) : M.IsExotic n (c • z) :=
  ⟨h.fixed.smul c, fun f hf => by
    have := congrArg (c * ·) (h.orth f hf)
    simpa [pair, Finset.mul_sum, mul_left_comm] using this⟩

theorem sub (h : M.IsExotic n z) (h' : M.IsExotic n w) : M.IsExotic n (z - w) :=
  ⟨h.fixed.sub h'.fixed, fun f hf => by
    have := congrArg₂ (· - ·) (h.orth f hf) (h'.orth f hf)
    simpa [pair, mul_sub, Finset.sum_sub_distrib] using this⟩

theorem lower (hi : i < 2 * n + 1) (h : M.IsExotic (n + 1) z) :
    M.IsExotic n (General.lower i z) where
  fixed := by
    obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · simpa using h.fixed.cap (x := x) (by omega)
    · simpa using h.fixed.merge (x := x) (by omega)
  orth f hf := by rw [← pair_raise hi, h.orth _ (hf.raise hi)]

theorem rotate (h : M.IsExotic n z) : M.IsExotic n (rotate z) := by
  refine ⟨h.fixed.rotate, fun f hf => ?_⟩
  obtain _ | n := n
  · rw [← h.orth f hf]
    exact pair_congr (fun _ _ => rfl) fun I hI => by
      simp [MagicUnitary.rotate, List.length_eq_zero_iff.1 hI]
  have hiterate : ∀ j : ℕ, IsNoncrossing (n + 1) fun I => f (I.rotate j) := by
    intro j
    induction j with
    | zero => simpa using hf
    | succ j ih =>
      refine ih.rotate.congr fun I _ => ?_
      rw [MagicUnitary.rotate, List.rotate_rotate, add_comm]
  rw [← h.orth _ (hiterate n), pair, pair, ← sum_words_rotate n]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [mem_words] at hI
  rw [MagicUnitary.rotate, List.rotate_rotate, ← hI, List.rotate_length]

theorem conjReverse (h : M.IsExotic n z) : M.IsExotic n (conjReverse z) := by
  refine ⟨h.fixed.conjReverse, fun f hf => ?_⟩
  have := congrArg star (h.orth _ hf.conj.reverse)
  rw [star_zero, pair, star_sum] at this
  rw [pair, ← sum_words_reverse, ← this]
  exact Finset.sum_congr rfl fun I _ => by simp [MagicUnitary.conjReverse, mul_comm]

theorem eq_zero_of_isNoncrossing (h : M.IsExotic n z) (hz : IsNoncrossing n z) {I : Word N}
    (hI : I.length = n) : z I = 0 := by
  refine eq_zero_of_mass_eq_zero ?_ hI
  exact_mod_cast (pair_star_self n z).symm.trans (h.orth _ hz.conj)

end IsExotic

variable {M : MagicUnitary N A} {k : ℕ}

def IsFreeBelow (M : MagicUnitary N A) (k : ℕ) : Prop :=
  ∀ j < k, ∀ y, M.IsFixed j y → IsNoncrossing j y

theorem IsFirstDifference.isFreeBelow (h : M.IsFirstDifference k z) : M.IsFreeBelow k :=
  fun j hj y hy => isNoncrossing_iff.2 (h.lower j hj y hy)

namespace IsExotic

variable {w : Word N → ℂ}

theorem eq_zero (h : M.IsExotic n z) (hlow : M.IsFreeBelow k) (hn : n < k) {I : Word N}
    (hI : I.length = n) : z I = 0 := h.eq_zero_of_isNoncrossing (hlow n hn z h.fixed) hI

theorem isKilled (h : M.IsExotic k w) (hlow : M.IsFreeBelow k) : IsKilled (2 * k - 1) k w := by
  intro i hi I hI
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact (h.lower (by omega)).eq_zero hlow (by omega) (by omega)

end IsExotic

theorem IsFirstDifference.exists_isExotic (h : M.IsFirstDifference k z) :
    ∃ w, M.IsExotic k w ∧ mass k w = 1 := by
  obtain ⟨q, hq, horth⟩ := exists_orthogonal_split k z
  have hw : M.IsExotic k (z - q) := ⟨h.fixed.sub (hq.isFixed M), horth⟩
  have hne : mass k (z - q) ≠ 0 := fun h0 => h.not_free
    (hq.congr fun I hI => sub_eq_zero.1 (eq_zero_of_mass_eq_zero h0 hI)).isFree
  refine ⟨((√(mass k (z - q)))⁻¹ : ℂ) • (z - q), hw.smul _, ?_⟩
  have hpos := (mass_nonneg k (z - q)).lt_of_ne' hne
  have : mass k (((√(mass k (z - q)))⁻¹ : ℂ) • (z - q)) =
      (√(mass k (z - q)))⁻¹ ^ 2 * mass k (z - q) := by
    simp only [mass, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]
    simp
  rw [this, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hne]

end MagicUnitary

end MaxQSub.General
