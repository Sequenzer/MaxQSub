import MaxQSub.Magic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fintype

namespace MaxQSub

variable {A : Type*} [CStarAlgebra A]

theorem commute_of_pwp {p w : A} (hp : IsStarProjection p) (hw : IsStarProjection w)
    (h : p * w * p = p * w * p * w * p) : p * w = w * p := by
  have hp2 := hp.isIdempotentElem.eq
  have hw2 := hw.isIdempotentElem.eq
  have hx : star (w * p - p * w * p) * (w * p - p * w * p) = 0 := by
    calc star (w * p - p * w * p) * (w * p - p * w * p)
        = (p * w - p * w * p) * (w * p - p * w * p) := by
          simp [star_sub, star_mul, hp.isSelfAdjoint.star_eq, hw.isSelfAdjoint.star_eq, mul_assoc]
      _ = p * (w * w) * p - p * w * p * w * p - p * w * p * w * p
          + p * w * (p * p) * w * p := by noncomm_ring
      _ = 0 := by rw [hp2, hw2, ← h]; abel
  have h1 : w * p = p * w * p := sub_eq_zero.1 (star_mul_self_eq_zero.1 hx)
  have h2 : p * w = p * w * p := by
    simpa [star_mul, hp.isSelfAdjoint.star_eq, hw.isSelfAdjoint.star_eq, mul_assoc]
      using congrArg star h1
  rw [h2, h1]

theorem commute_iff_obstruction {p w : A} (hp : IsStarProjection p) (hw : IsStarProjection w) :
    p * w = w * p ↔ p * w - p * w * p = 0 := by
  constructor
  · intro h
    rw [h, mul_assoc, hp.isIdempotentElem.eq, sub_self]
  · intro h
    have h1 : p * w = p * w * p := sub_eq_zero.1 h
    have h2 : w * p = p * w * p := by
      simpa [star_mul, hp.isSelfAdjoint.star_eq, hw.isSelfAdjoint.star_eq, mul_assoc]
        using congrArg star h1
    rw [h2, ← h1]

theorem obstruction_of_split {p w y : A} (hp : IsStarProjection p) (hw : IsStarProjection w)
    (hy : y * p = 0)
    (h : p * w - p * w * p = (p * w - p * w * p) * y + (p * w - p * w * p) * w) :
    p * w - p * w * p = 0 := by
  have hp2 := hp.isIdempotentElem.eq
  have hw2 := hw.isIdempotentElem.eq
  have key : p * w * p - p * w * p * w * p = 0 := by
    calc p * w * p - p * w * p * w * p
        = (p * w - p * w * p) * (y * p) + (p * (w * w) * p - p * w * p * w * p) := by
          rw [hy, hw2, mul_zero, zero_add]
      _ = ((p * w - p * w * p) * y + (p * w - p * w * p) * w) * p := by noncomm_ring
      _ = p * w * p - p * w * (p * p) := by rw [← h]; noncomm_ring
      _ = 0 := by rw [hp2, sub_self]
  exact (commute_iff_obstruction hp hw).1 (commute_of_pwp hp hw (sub_eq_zero.1 key))

theorem pwpzp_eq_zero {p w y z : A} (hp : IsStarProjection p) (hy : y * p = 0)
    (hwz : w * z = 0)
    (h : p * w - p * w * p = (p * w - p * w * p) * y + (p * w - p * w * p) * z) :
    p * w * p * z * p = 0 := by
  have hp2 := hp.isIdempotentElem.eq
  have hxz : (p * w - p * w * p) * z * p = 0 := by
    calc (p * w - p * w * p) * z * p
        = ((p * w - p * w * p) * y + (p * w - p * w * p) * z) * p
          - (p * w - p * w * p) * (y * p) := by noncomm_ring
      _ = p * w * p - p * w * (p * p) := by rw [← h, hy, mul_zero, sub_zero]; noncomm_ring
      _ = 0 := by rw [hp2, sub_self]
  calc p * w * p * z * p = p * (w * z) * p - (p * w - p * w * p) * z * p := by noncomm_ring
    _ = 0 := by rw [hwz, hxz]; simp

theorem exists_perm_extend {m : ℕ} {f g : Fin m → Fin 6} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ σ : Equiv.Perm (Fin 6), ∀ i, σ (f i) = g i := by
  classical
  let e : Set.range f ≃ Set.range g := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (f i) ⟨i, rfl⟩]
  simp [e]

theorem injective2 {a b : Fin 6} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i i' h
  fin_cases i <;> fin_cases i' <;> simp_all

theorem injective4 {a b c d : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i i' h
  fin_cases i <;> fin_cases i' <;> simp_all

namespace MagicUnitary

variable (M : MagicUnitary A)

theorem obstruction_i (a b c j : Fin 6) :
    M.u a c * M.u b j = M.u b j * M.u a c ↔
      M.u a c * M.u b j - M.u a c * M.u b j * M.u a c = 0 :=
  commute_iff_obstruction (M.proj a c) (M.proj b j)

theorem obstruction_ii {a b c j : Fin 6} (hab : a ≠ b) (hcj : c ≠ j)
    (H : ∀ s, s ≠ a → s ≠ b →
      (M.u a c * M.u b j - M.u a c * M.u b j * M.u a c) * M.u s j = 0) :
    M.u a c * M.u b j - M.u a c * M.u b j * M.u a c = 0 := by
  refine obstruction_of_split (M.proj a c) (M.proj b j) (M.row_orth a hcj.symm) ?_
  calc _ = (M.u a c * M.u b j - M.u a c * M.u b j * M.u a c) * ∑ s, M.u s j := by
        rw [M.col, mul_one]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Fintype.sum_eq_add a b hab (fun s hs => H s hs.1 hs.2)

theorem obstruction_iii {a b c j : Fin 6} (hab : a ≠ b)
    (H : ∀ s, s ≠ a → s ≠ b → ∀ k, k ≠ c → k ≠ j →
      (M.u a c * M.u b j - M.u a c * M.u b j * M.u a c) * M.u s k = 0) :
    M.u a c * M.u b j - M.u a c * M.u b j * M.u a c = 0 := by
  have hterm : ∀ k, k ≠ j →
      M.u a c * M.u b j * M.u a c * M.u b k * M.u a c = 0 := by
    intro k hkj
    by_cases hkc : k = c
    · rw [hkc, mul_assoc _ (M.u b c), M.col_orth c hab.symm, mul_zero]
    · refine pwpzp_eq_zero (M.proj a c) (M.row_orth a hkc) (M.row_orth b (Ne.symm hkj)) ?_
      calc _ = (M.u a c * M.u b j - M.u a c * M.u b j * M.u a c) * ∑ s, M.u s k := by
            rw [M.col, mul_one]
        _ = _ := by
            rw [Finset.mul_sum]
            exact Fintype.sum_eq_add a b hab (fun s hs => H s hs.1 hs.2 k hkc hkj)
  have hsum : M.u a c * M.u b j * M.u a c * (∑ k, M.u b k) * M.u a c =
      M.u a c * M.u b j * M.u a c * M.u b j * M.u a c := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_eq_single j hterm
  have key : M.u a c * M.u b j * M.u a c =
      M.u a c * M.u b j * M.u a c * M.u b j * M.u a c := by
    rw [← hsum, M.row, mul_one, mul_assoc (M.u a c * M.u b j) (M.u a c) (M.u a c), M.idem]
  exact (M.obstruction_i a b c j).1 (commute_of_pwp (M.proj a c) (M.proj b j) key)

theorem commute_iff_mono {a b c j : Fin 6} :
    M.u a c * M.u b j = M.u b j * M.u a c ↔ ∀ k, k ≠ c → M.mono [(a, c), (b, j), (a, k)] = 0 := by
  constructor
  · intro h k hkc
    calc M.mono [(a, c), (b, j), (a, k)] = M.u b j * (M.u a c * M.u a k) := by
          simp only [mono, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          rw [← mul_assoc, h, mul_assoc]
      _ = 0 := by rw [M.row_orth a (Ne.symm hkc), mul_zero]
  · intro h
    refine (M.obstruction_i a b c j).2 (sub_eq_zero.2 ?_)
    calc M.u a c * M.u b j = M.u a c * M.u b j * ∑ k, M.u a k := by rw [M.row, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Fintype.sum_eq_single c fun k hk => by simpa [mono, mul_assoc] using h k hk

theorem deg3_commute (hM : M.Symmetric) {a b e c j : Fin 6}
    (hae : a ≠ e) (hbe : b ≠ e) (hcj : c ≠ j)
    (hm : M.mono [(a, c), (b, j), (e, c)] = 0) :
    M.u a c * M.u b j = M.u b j * M.u a c := by
  have hzero : ∀ r, r ≠ a → r ≠ b → M.u a c * M.u b j * M.u r c = 0 := by
    intro r hra hrb
    have := hM _ hm (Equiv.swap e r) 1
    simpa [mono, relabel, Equiv.swap_apply_of_ne_of_ne, hae, hbe, hra.symm, hrb.symm,
      mul_assoc] using this
  refine (M.obstruction_i a b c j).2 (sub_eq_zero.2 ?_)
  calc _ = M.u a c * M.u b j * ∑ r, M.u r c := by rw [M.col, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Fintype.sum_eq_single a (fun r hra => ?_)
      by_cases hrb : r = b
      · rw [hrb, mul_assoc, M.row_orth b hcj.symm, mul_zero]
      · exact hzero r hra hrb

theorem obs_mul_eq_zero {a b c j k s : Fin 6} (hcj : c ≠ j) (hkc : k ≠ c)
    (hv : ∀ r, r ≠ a → r ≠ b → r ≠ s → M.mono [(a, c), (b, j), (r, c), (s, k)] = 0) :
    (M.u a c * M.u b j - M.u a c * M.u b j * M.u a c) * M.u s k = 0 := by
  rw [sub_mul, sub_eq_zero]
  calc M.u a c * M.u b j * M.u s k = M.u a c * M.u b j * (∑ t, M.u t c) * M.u s k := by
        rw [M.col, mul_one]
    _ = M.u a c * M.u b j * M.u a c * M.u s k := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_eq_single a (fun t hta => ?_)
      by_cases htb : t = b
      · rw [htb, mul_assoc (M.u a c), M.row_orth b hcj.symm, mul_zero, zero_mul]
      by_cases hts : t = s
      · rw [hts, mul_assoc, M.row_orth s hkc.symm, mul_zero]
      · simpa [mono, mul_assoc] using hv t hta htb hts

theorem deg4_13 (hM : M.Symmetric) {a b e f c j k : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hcj : c ≠ j) (hkc : k ≠ c)
    (hm : M.mono [(a, c), (b, j), (e, c), (f, k)] = 0) :
    M.u a c * M.u b j = M.u b j * M.u a c := by
  have hperm : ∀ r s, r ≠ a → r ≠ b → s ≠ a → s ≠ b → r ≠ s →
      ∀ τ : Equiv.Perm (Fin 6), τ c = c → τ j = j →
      M.mono [(a, c), (b, j), (r, c), (s, τ k)] = 0 := by
    intro r s hra hrb hsa hsb hrs τ hτc hτj
    obtain ⟨σ, hσ⟩ := exists_perm_extend (injective4 hab hae haf hbe hbf hef)
      (injective4 hab hra.symm hsa.symm hrb.symm hsb.symm hrs)
    have h0 := hσ 0
    have h1 := hσ 1
    have h2 := hσ 2
    have h3 := hσ 3
    simp only [Matrix.cons_val] at h0 h1 h2 h3
    simpa [relabel, h0, h1, h2, h3, hτc, hτj] using hM _ hm σ τ
  refine (M.obstruction_i a b c j).2 ?_
  by_cases hkj : k = j
  · refine M.obstruction_ii hab hcj (fun s hsa hsb => M.obs_mul_eq_zero hcj hcj.symm ?_)
    intro r hra hrb hrs
    simpa [hkj] using hperm r s hra hrb hsa hsb hrs 1 rfl rfl
  · refine M.obstruction_iii hab (fun s hsa hsb k' hk'c hk'j => M.obs_mul_eq_zero hcj hk'c ?_)
    intro r hra hrb hrs
    simpa using hperm r s hra hrb hsa hsb hrs (Equiv.swap k k')
      (Equiv.swap_apply_of_ne_of_ne hkc.symm hk'c.symm)
      (Equiv.swap_apply_of_ne_of_ne (Ne.symm hkj) (Ne.symm hk'j))

theorem deg4_24 (hM : M.Symmetric) {a b e f c j k : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (haf : a ≠ f) (hbe : b ≠ e) (hbf : b ≠ f) (hef : e ≠ f)
    (hcj : c ≠ j) (hkc : k ≠ c)
    (hm : M.mono [(f, k), (a, c), (b, j), (e, c)] = 0) :
    M.u e c * M.u b j = M.u b j * M.u e c :=
  M.deg4_13 hM hbe.symm hae.symm hef hab.symm hbf haf hcj hkc
    (by simpa using M.mono_reverse_eq_zero hm)

theorem deg4_14 (hM : M.Symmetric) {a b e f c j k : Fin 6}
    (hab : a ≠ b) (haf : a ≠ f) (hbe : b ≠ e) (hef : e ≠ f)
    (hcj : c ≠ j) (hck : c ≠ k) (hjk : j ≠ k)
    (hm : M.mono [(a, c), (b, j), (e, k), (f, c)] = 0) :
    M.u a c * M.u e k = M.u e k * M.u a c := by
  refine M.deg3_commute hM haf hef hck ?_
  have hl : ∀ l, l ≠ j → M.u a c * M.u b l * M.u e k * M.u f c = 0 := by
    intro l hlj
    by_cases hlc : l = c
    · rw [hlc, M.col_orth c hab, zero_mul, zero_mul]
    by_cases hlk : l = k
    · rw [hlk, mul_assoc (M.u a c), M.col_orth k hbe, mul_zero, zero_mul]
    simpa [relabel, mono, Equiv.swap_apply_of_ne_of_ne, hcj, Ne.symm hlc, Ne.symm hjk,
      Ne.symm hlk, mul_assoc] using hM _ hm 1 (Equiv.swap j l)
  calc M.mono [(a, c), (e, k), (f, c)] = M.u a c * (∑ l, M.u b l) * M.u e k * M.u f c := by
        simp [mono, M.row, mul_assoc]
    _ = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun l _ => ?_)
      by_cases hlj : l = j
      · rw [hlj]
        simpa [mono, mul_assoc] using hm
      · exact hl l hlj

theorem deg4_repeat (hM : M.Symmetric) {a b c j k : Fin 6}
    (hab : a ≠ b) (hck : c ≠ k) (hjk : j ≠ k)
    (hm : M.mono [(a, c), (b, j), (a, c), (b, k)] = 0) :
    M.u a c * M.u b j = M.u b j * M.u a c := by
  have hl : ∀ l, l ≠ j → M.u a c * M.u b j * M.u a c * M.u b l = 0 := by
    intro l hlj
    by_cases hlc : l = c
    · rw [hlc, mul_assoc _ (M.u a c), M.col_orth c hab, mul_zero]
    simpa [relabel, mono, mul_assoc, Equiv.swap_apply_of_ne_of_ne, hck, hjk,
      Ne.symm hlc, Ne.symm hlj] using hM _ hm 1 (Equiv.swap k l)
  have hw : M.u a c * M.u b j * M.u a c * M.u b j = M.u a c * M.u b j * M.u a c := by
    calc _ = M.u a c * M.u b j * M.u a c * ∑ l, M.u b l := by
          rw [Finset.mul_sum]
          exact (Fintype.sum_eq_single j hl).symm
      _ = _ := by rw [M.row, mul_one]
  refine commute_of_pwp (M.proj a c) (M.proj b j) ?_
  calc M.u a c * M.u b j * M.u a c = M.u a c * M.u b j * (M.u a c * M.u a c) := by rw [M.idem]
    _ = M.u a c * M.u b j * M.u a c * M.u b j * M.u a c := by rw [hw, ← mul_assoc]

theorem deg4_double (hM : M.Symmetric) {a b e c j k : Fin 6}
    (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) (hcj : c ≠ j) (hck : c ≠ k)
    (hm : M.mono [(a, c), (b, j), (a, k), (e, j)] = 0) :
    M.u e j * M.u a k = M.u a k * M.u e j := by
  have hr : ∀ r, r ≠ e → M.u a c * M.u r j * M.u a k * M.u e j = 0 := by
    intro r hre
    by_cases hra : r = a
    · rw [hra, M.row_orth a hcj, zero_mul, zero_mul]
    simpa [relabel, mono, mul_assoc, Equiv.swap_apply_of_ne_of_ne, hab, hae, Ne.symm hbe,
      Ne.symm hra, Ne.symm hre] using hM _ hm (Equiv.swap b r) 1
  have hsum : M.u a c * M.u e j * M.u a k * M.u e j = 0 := by
    calc _ = ∑ r, M.u a c * M.u r j * M.u a k * M.u e j :=
          (Fintype.sum_eq_single e hr).symm
      _ = M.u a c * (∑ r, M.u r j) * M.u a k * M.u e j := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ = 0 := by rw [M.col, mul_one, M.row_orth a hck, zero_mul]
  refine M.deg4_repeat hM (Ne.symm hae) hcj.symm hck.symm ?_
  simpa [mono, mul_assoc] using M.mono_reverse_eq_zero (l := [(a, c), (e, j), (a, k), (e, j)])
    (by simpa [mono, mul_assoc] using hsum)

end MagicUnitary

end MaxQSub
