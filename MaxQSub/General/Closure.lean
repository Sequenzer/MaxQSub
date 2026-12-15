import MaxQSub.General.Pairing
import MaxQSub.General.Fixed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace MaxQSub.General

variable {N : ℕ}

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (M : MagicUnitary N A)

def act (k : ℕ) (F : Word N → A) : Word N → A := fun I => ∑ J ∈ words N k, M.coeff I J * F J

theorem act_cons (k : ℕ) (F : Word N → A) (i : Fin N) (I : Word N) :
    M.act (k + 1) F (i :: I) = ∑ j, M.u i j * M.act k (fun J => F (j :: J)) I := by
  simp only [act, sum_words_succ, coeff, Finset.mul_sum, mul_assoc]

theorem isFixed_iff_act {k : ℕ} {z : Word N → ℂ} :
    M.IsFixed k z ↔ ∀ I, I.length = k → M.act k (fun J => z J • 1) I = z I • 1 := by
  simp [IsFixed, act]

theorem mul_cap (a : A) (x : ℕ) (F : Word N → A) (I : Word N) :
    a * cap x F I = cap x (fun J => a * F J) I := map_cap (LinearMap.mulLeft ℂ a) x F I

theorem mul_merge (a : A) (x : ℕ) (F : Word N → A) (I : Word N) :
    a * merge x F I = merge x (fun J => a * F J) I := map_merge (LinearMap.mulLeft ℂ a) x F I

theorem mul_single (a : A) (x : ℕ) (F : Word N → A) (I : Word N) :
    a * single x F I = single x (fun J => a * F J) I := map_single (LinearMap.mulLeft ℂ a) x F I

theorem mul_dup (a : A) (x : ℕ) (F : Word N → A) (I : Word N) :
    a * dup x F I = dup x (fun J => a * F J) I := map_dup (LinearMap.mulLeft ℂ a) x F I

end MagicUnitary

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (M : MagicUnitary N A)

theorem row_mul (i j j' : Fin N) : M.u i j * M.u i j' = if j = j' then M.u i j else 0 := by
  split_ifs with h
  · rw [h, M.idem]
  · exact M.row_orth i h

theorem col_mul (i i' j : Fin N) : M.u i j * M.u i' j = if i = i' then M.u i j else 0 := by
  split_ifs with h
  · rw [h, M.idem]
  · exact M.col_orth j h

theorem cap_act {k x : ℕ} (hx : x ≤ k) (F : Word N → A) {I : Word N} (hI : I.length = k) :
    cap x (M.act (k + 1) F) I = M.act k (cap x F) I := by
  induction x generalizing k F I with
  | zero =>
    simp only [cap_zero, act_cons]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, M.col, one_mul]
    simp only [act, cap_zero, Finset.mul_sum]
    exact Finset.sum_comm
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [cap_cons, act_cons, cap_sum, ← mul_cap]
    exact Finset.sum_congr rfl fun j _ => by rw [ih (by omega) _ (by simpa using hI)]

theorem merge_act {k x : ℕ} (hx : x < k) (F : Word N → A) {I : Word N} (hI : I.length = k) :
    merge x (M.act (k + 1) F) I = M.act k (merge x F) I := by
  induction x generalizing k F I with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [merge_zero, act_cons, Finset.mul_sum, ← mul_assoc, row_mul]
    simp
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [merge_cons, act_cons, merge_sum, ← mul_merge]
    exact Finset.sum_congr rfl fun j _ => by rw [ih (by omega) _ (by simpa using hI)]

theorem single_act {k x : ℕ} (hx : x ≤ k) (F : Word N → A) {I : Word N} (hI : I.length = k + 1) :
    single x (M.act k F) I = M.act (k + 1) (single x F) I := by
  induction x generalizing k F I with
  | zero =>
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [single_zero, act_cons, ← Finset.sum_mul, M.row, one_mul]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [single_cons, act_cons, single_sum, ← mul_single]
    exact Finset.sum_congr rfl fun j _ => by rw [← ih (by omega) _ (by simpa using hI)]

theorem dup_act {k x : ℕ} (hx : x < k) (F : Word N → A) {I : Word N} (hI : I.length = k + 1) :
    dup x (M.act k F) I = M.act (k + 1) (dup x F) I := by
  induction x generalizing k F I with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, _ | ⟨i', I⟩⟩ := I
    · simp at hI
    · simp at hI
    have hd : ∀ j j' : Fin N, M.act k (fun J => dup 0 F (j :: j' :: J)) I =
        if j = j' then M.act k (fun J => F (j :: J)) I else 0 := by
      intro j j'
      split_ifs with h <;> simp [h, act]
    have h : M.act (k + 1 + 1) (dup 0 F) (i :: i' :: I) =
        ∑ j, M.u i j * ∑ j', M.u i' j' * M.act k (fun J => dup 0 F (j :: j' :: J)) I := by
      simp only [act_cons]
    rw [h, dup_zero, act_cons]
    simp only [hd, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← mul_assoc,
      col_mul, ite_mul, zero_mul]
    split_ifs <;> simp
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    obtain _ | ⟨i, I⟩ := I
    · simp at hI
    simp only [dup_cons, act_cons, dup_sum, ← mul_dup]
    exact Finset.sum_congr rfl fun j _ => by rw [← ih (by omega) _ (by simpa using hI)]

section Closure

variable {M} {k x : ℕ} {z z' : Word N → ℂ}

theorem IsFixed.congr (h : M.IsFixed k z) (hz : ∀ I, I.length = k → z' I = z I) :
    M.IsFixed k z' := fun I hI => by
  rw [hz I hI, ← h I hI]
  exact Finset.sum_congr rfl fun J hJ => by rw [hz J (mem_words.1 hJ)]

theorem IsFixed.add (h : M.IsFixed k z) (h' : M.IsFixed k z') : M.IsFixed k (z + z') :=
  fun I hI => by simp [add_smul, Finset.sum_add_distrib, h I hI, h' I hI]

theorem IsFixed.smul (c : ℂ) (h : M.IsFixed k z) : M.IsFixed k (c • z) :=
  fun I hI => by simp [mul_smul, ← Finset.smul_sum, h I hI]

theorem IsFixed.sub (h : M.IsFixed k z) (h' : M.IsFixed k z') : M.IsFixed k (z - z') := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem smul_one_cap (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    cap x z I • (1 : A) = cap x (fun J => z J • 1) I :=
  map_cap (LinearMap.toSpanSingleton ℂ A 1) x z I

theorem smul_one_merge (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    merge x z I • (1 : A) = merge x (fun J => z J • 1) I :=
  map_merge (LinearMap.toSpanSingleton ℂ A 1) x z I

theorem smul_one_single (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    single x z I • (1 : A) = single x (fun J => z J • 1) I :=
  map_single (LinearMap.toSpanSingleton ℂ A 1) x z I

theorem smul_one_dup (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    dup x z I • (1 : A) = dup x (fun J => z J • 1) I :=
  map_dup (LinearMap.toSpanSingleton ℂ A 1) x z I

theorem IsFixed.cap (hx : x ≤ k) (h : M.IsFixed (k + 1) z) : M.IsFixed k (cap x z) := by
  rw [isFixed_iff_act] at h ⊢
  intro I hI
  simp only [smul_one_cap]
  exact (M.cap_act hx _ hI).symm.trans (cap_congr hx h hI)

theorem IsFixed.merge (hx : x < k) (h : M.IsFixed (k + 1) z) : M.IsFixed k (merge x z) := by
  rw [isFixed_iff_act] at h ⊢
  intro I hI
  simp only [smul_one_merge]
  exact (M.merge_act hx _ hI).symm.trans (merge_congr hx h hI)

theorem IsFixed.single (hx : x ≤ k) (h : M.IsFixed k z) : M.IsFixed (k + 1) (single x z) := by
  rw [isFixed_iff_act] at h ⊢
  intro I hI
  simp only [smul_one_single]
  exact (M.single_act hx _ hI).symm.trans (single_congr h hI)

theorem IsFixed.dup (hx : x < k) (h : M.IsFixed k z) : M.IsFixed (k + 1) (dup x z) := by
  rw [isFixed_iff_act] at h ⊢
  intro I hI
  simp only [smul_one_dup]
  exact (M.dup_act hx _ hI).symm.trans (dup_congr h hI)

end Closure

theorem coeff_append {I J : Word N} (h : I.length = J.length) (I' J' : Word N) :
    M.coeff (I ++ I') (J ++ J') = M.coeff I J * M.coeff I' J' := by
  induction I generalizing J with
  | nil => cases J <;> simp_all [coeff]
  | cons i I ih => cases J <;> simp_all [coeff, mul_assoc]

theorem star_coeff {I J : Word N} (h : I.length = J.length) :
    star (M.coeff I J) = M.coeff I.reverse J.reverse := by
  induction I generalizing J with
  | nil => cases J <;> simp_all [coeff]
  | cons i I ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      rw [List.reverse_cons, List.reverse_cons, coeff_append _ (by simpa using h)]
      simp [coeff, M.star_u, ih (by simpa using h)]

theorem sum_words_snoc {E : Type*} [AddCommMonoid E] (k : ℕ) (f : Word N → E) :
    ∑ I ∈ words N (k + 1), f I = ∑ I ∈ words N k, ∑ a, f (I ++ [a]) := by
  rw [sum_words_add]
  simp only [sum_words_succ, sum_words_zero]

def rotate (z : Word N → ℂ) : Word N → ℂ := fun I => z (I.rotate 1)

def conjReverse (z : Word N → ℂ) : Word N → ℂ := fun I => star (z I.reverse)

def tensor (k : ℕ) (z z' : Word N → ℂ) : Word N → ℂ := fun I => z (I.take k) * z' (I.drop k)

theorem IsFixed.sum_snoc {M : MagicUnitary N A} {k : ℕ} {z : Word N → ℂ} (h : M.IsFixed (k + 1) z)
    {I : Word N} (hI : I.length = k) (a : Fin N) :
    ∑ J ∈ words N k, z (J ++ [a]) • M.coeff I J = ∑ i, z (I ++ [i]) • M.u i a := by
  have hi : ∀ i, z (I ++ [i]) • M.u i a =
      ∑ J ∈ words N k, z (J ++ [a]) • (M.coeff I J * M.u i a) := fun i => by
    have := congrArg (· * M.u i a) (h (I ++ [i]) (by simp [hI]))
    simp only [sum_words_snoc, smul_mul_assoc, one_mul] at this
    rw [← this, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.sum_mul, Finset.sum_eq_single a]
    · rw [coeff_append _ (by rw [hI, mem_words.1 hJ])]
      simp [coeff, mul_assoc, M.idem]
    · intro b _ hb
      rw [coeff_append _ (by rw [hI, mem_words.1 hJ])]
      simp [coeff, mul_assoc, M.row_orth i hb]
    · simp
  simp only [hi]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, ← Finset.mul_sum, M.col, mul_one]

theorem IsFixed.rotate {M : MagicUnitary N A} {k : ℕ} {z : Word N → ℂ} (h : M.IsFixed k z) :
    M.IsFixed k (rotate z) := by
  obtain _ | k := k
  · exact h.congr fun I hI => by simp [MagicUnitary.rotate, List.length_eq_zero_iff.1 hI]
  intro I hI
  obtain _ | ⟨i, I⟩ := I
  · simp at hI
  have hI' : I.length = k := by simpa using hI
  simp only [sum_words_succ, MagicUnitary.rotate, List.rotate_cons_succ, List.rotate_zero, coeff,
    ← mul_smul_comm, ← Finset.mul_sum, h.sum_snoc hI']
  have hj : ∀ j, M.u i j * ∑ i', z (I ++ [i']) • M.u i' j = z (I ++ [i]) • M.u i j := fun j => by
    simp [Finset.mul_sum, col_mul]
  simp only [hj, ← Finset.smul_sum, M.row]

theorem IsFixed.conjReverse {M : MagicUnitary N A} {k : ℕ} {z : Word N → ℂ} (h : M.IsFixed k z) :
    M.IsFixed k (conjReverse z) := by
  intro I hI
  have := congrArg star (h I.reverse (by simpa using hI))
  rw [star_sum, star_smul, star_one] at this
  rw [MagicUnitary.conjReverse, ← this, ← sum_words_reverse]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [star_smul, star_coeff _ (by simp [hI, mem_words.1 hJ]), List.reverse_reverse,
    MagicUnitary.conjReverse, List.reverse_reverse]

theorem IsFixed.tensor {M : MagicUnitary N A} {k l : ℕ} {z z' : Word N → ℂ} (h : M.IsFixed k z)
    (h' : M.IsFixed l z') : M.IsFixed (k + l) (tensor k z z') := by
  intro I hI
  have hk : (I.take k).length = k := by simp [hI]
  have hl : (I.drop k).length = l := by simp [hI]
  have hsum : ∀ J ∈ words N k, ∀ J' ∈ words N l,
      MagicUnitary.tensor k z z' (J ++ J') • M.coeff I (J ++ J') =
        z J • M.coeff (I.take k) J * z' J' • M.coeff (I.drop k) J' := fun J hJ J' _ => by
    have hJ := mem_words.1 hJ
    conv_lhs => rw [← List.take_append_drop k I, coeff_append _ (hk.trans hJ.symm)]
    simp [MagicUnitary.tensor, ← hJ, smul_smul, mul_comm]
  rw [sum_words_add, Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl (hsum J hJ)]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h _ hk, h' _ hl]
  simp [MagicUnitary.tensor, smul_smul, mul_comm]

end MagicUnitary

inductive IsNoncrossing : ℕ → (Word N → ℂ) → Prop
  | unit : IsNoncrossing 0 fun _ => 1
  | zero {k} : IsNoncrossing k 0
  | single {k x z} (hx : x ≤ k) : IsNoncrossing k z → IsNoncrossing (k + 1) (single x z)
  | dup {k x z} (hx : x < k) : IsNoncrossing k z → IsNoncrossing (k + 1) (dup x z)
  | add {k z z'} : IsNoncrossing k z → IsNoncrossing k z' → IsNoncrossing k (z + z')
  | smul {k z} (c : ℂ) : IsNoncrossing k z → IsNoncrossing k (c • z)
  | congr {k z z'} : IsNoncrossing k z → (∀ I, I.length = k → z' I = z I) → IsNoncrossing k z'

variable (N) in
def noncrossingSpace (k : ℕ) : Submodule ℂ (Word N → ℂ) where
  carrier := {z | IsNoncrossing k z ∧ ∀ I, I.length ≠ k → z I = 0}
  zero_mem' := ⟨.zero, fun _ _ => rfl⟩
  add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨hx.add hy, fun I hI => by simp [hx' I hI, hy' I hI]⟩
  smul_mem' := fun c _ ⟨hx, hx'⟩ => ⟨hx.smul c, fun I hI => by simp [hx' I hI]⟩

theorem exists_isFree (k : ℕ) : ∃ T : Kernel N, IsFree 0 k T := by
  induction k with
  | zero => exact ⟨_, .id⟩
  | succ k ih => exact ih.imp' _ fun _ h => h.single (Nat.zero_le k)

theorem IsNoncrossing.isFree {k : ℕ} {z : Word N → ℂ} (h : IsNoncrossing k z) :
    ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I [] := by
  induction h with
  | unit => exact ⟨_, .id, fun I hI => by simp [idKernel, List.length_eq_zero_iff.1 hI]⟩
  | @zero k =>
    obtain ⟨T, hT⟩ := exists_isFree (N := N) k
    exact ⟨_, hT.smul 0, fun I _ => by simp⟩
  | single hx _ ih =>
    obtain ⟨T, hT, hz⟩ := ih
    refine ⟨_, hT.single hx, fun I hI => ?_⟩
    rw [single_congr hz hI]
    exact (map_single (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) _ T I).symm
  | dup hx _ ih =>
    obtain ⟨T, hT, hz⟩ := ih
    refine ⟨_, hT.dup hx, fun I hI => ?_⟩
    rw [dup_congr hz hI]
    exact (map_dup (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) _ T I).symm
  | add _ _ ih ih' =>
    obtain ⟨T, hT, hz⟩ := ih
    obtain ⟨T', hT', hz'⟩ := ih'
    exact ⟨_, hT.add hT', fun I hI => by simp [hz I hI, hz' I hI]⟩
  | smul c _ ih =>
    obtain ⟨T, hT, hz⟩ := ih
    exact ⟨_, hT.smul c, fun I hI => by simp [hz I hI]⟩
  | congr _ h ih =>
    obtain ⟨T, hT, hz⟩ := ih
    exact ⟨T, hT, fun I hI => by rw [h I hI, hz I hI]⟩

theorem Reduction.le {a b : ℕ} {T : Kernel N} (h : Reduction a b T) : b ≤ a := by
  induction h <;> omega

theorem NormalForm.isNoncrossing {a k : ℕ} {T : Kernel N} (h : NormalForm a k T) (ha : a = 0) :
    IsNoncrossing k fun I => T I [] := by
  induction h with
  | reduction h =>
    rename_i b T
    obtain rfl : b = 0 := by have := h.le; omega
    exact (IsNoncrossing.unit.smul _).congr fun I hI => by
      rw [List.length_eq_zero_iff.1 hI, Pi.smul_apply, smul_eq_mul, mul_one]
  | single hx _ ih =>
    exact (ih.single hx).congr fun I _ =>
      map_single (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) _ _ I
  | dup hx _ ih =>
    exact (ih.dup hx).congr fun I _ =>
      map_dup (LinearMap.proj (R := ℂ) (φ := fun _ : Word N => ℂ) []) _ _ I

theorem isNoncrossing_iff {k : ℕ} {z : Word N → ℂ} :
    IsNoncrossing k z ↔ ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I [] := by
  refine ⟨IsNoncrossing.isFree, fun ⟨T, hT, hz⟩ => ?_⟩
  obtain ⟨S, hS, hTS⟩ := hT.spanned
  have key : IsNoncrossing k fun I => S I [] := by
    clear hTS
    induction hS using Submodule.span_induction with
    | mem S hS => exact hS.isNoncrossing rfl
    | zero => exact .zero
    | add _ _ _ _ h h' => exact h.add h'
    | smul c _ _ h => exact h.smul c
  exact key.congr fun I hI => by rw [hz I hI, hTS I hI]

theorem star_single (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    star (single x z I) = single x (fun J => star (z J)) I := by
  induction x generalizing z I with
  | zero => cases I <;> simp
  | succ x ih => cases I <;> simp [ih]

theorem star_dup (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    star (dup x z I) = dup x (fun J => star (z J)) I := by
  induction x generalizing z I with
  | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp [apply_ite (star : ℂ → ℂ)]
  | succ x ih => cases I <;> simp [ih]

theorem single_prefix {E : Type*} [AddCommGroup E] {x : ℕ} (T : Word N → E) {I : Word N}
    (h : x < I.length) (K : Word N) :
    single x T (I ++ K) = single x (fun J => T (J ++ K)) I := by
  induction x generalizing T I with
  | zero => cases I <;> simp_all
  | succ x ih => cases I <;> simp_all

theorem dup_prefix {E : Type*} [AddCommGroup E] {x : ℕ} (T : Word N → E) {I : Word N}
    (h : x + 1 < I.length) (K : Word N) :
    dup x T (I ++ K) = dup x (fun J => T (J ++ K)) I := by
  induction x generalizing T I with
  | zero => rcases I with _ | ⟨i, _ | ⟨i', I⟩⟩ <;> simp_all
  | succ x ih => cases I <;> simp_all

theorem map_word_single (σ : Equiv.Perm (Fin N)) (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    single x z (I.map σ) = single x (fun J => z (J.map σ)) I := by
  induction x generalizing z I with
  | zero => cases I <;> simp
  | succ x ih => cases I <;> simp [ih]

theorem map_word_dup (σ : Equiv.Perm (Fin N)) (x : ℕ) (z : Word N → ℂ) (I : Word N) :
    dup x z (I.map σ) = dup x (fun J => z (J.map σ)) I := by
  induction x generalizing z I with
  | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp
  | succ x ih => cases I <;> simp [ih]

namespace IsNoncrossing

variable {k : ℕ} {z : Word N → ℂ}

theorem map_perm (h : IsNoncrossing k z) (σ : Equiv.Perm (Fin N)) {I : Word N}
    (hI : I.length = k) : z (I.map σ) = z I := by
  induction h generalizing I with
  | unit => rfl
  | zero => rfl
  | single hx _ ih => rw [map_word_single, single_congr (fun J hJ => ih hJ) hI]
  | dup hx _ ih => rw [map_word_dup, dup_congr (fun J hJ => ih hJ) hI]
  | add _ _ h h' => simp [h hI, h' hI]
  | smul c _ h => simp [h hI]
  | congr _ h ih => rw [h _ (by simpa using hI), h _ hI, ih hI]

theorem conj (h : IsNoncrossing k z) : IsNoncrossing k fun I => star (z I) := by
  induction h with
  | unit => exact unit.congr fun _ _ => by simp
  | zero => exact zero.congr fun _ _ => by simp
  | single hx _ ih => exact (ih.single hx).congr fun I _ => star_single _ _ I
  | dup hx _ ih => exact (ih.dup hx).congr fun I _ => star_dup _ _ I
  | add _ _ h h' => exact (h.add h').congr fun _ _ => by simp
  | smul c _ h => exact (h.smul (star c)).congr fun _ _ => by simp
  | congr _ h ih => exact ih.congr fun I hI => by rw [h I hI]

theorem neg (h : IsNoncrossing k z) : IsNoncrossing k (-z) := by simpa using h.smul (-1)

end IsNoncrossing

def closeUp (z : Word N → ℂ) : Word N → ℂ
  | [] => 0
  | i :: I => if I.getLast? = some i then z I.dropLast else 0

def cyclicDup (z : Word N → ℂ) : Word N → ℂ
  | [] => 0
  | i :: I => if I.getLast? = some i then z (i :: I.dropLast) else 0

theorem closeUp_ends (z : Word N → ℂ) (i j : Fin N) (I : Word N) :
    closeUp z (i :: (I ++ [j])) = if j = i then z I else 0 := by simp [closeUp]

theorem cyclicDup_ends (z : Word N → ℂ) (i j : Fin N) (I : Word N) :
    cyclicDup z (i :: (I ++ [j])) = if j = i then z (i :: I) else 0 := by simp [cyclicDup]

theorem exists_ends {k : ℕ} {L : Word N} (h : L.length = k + 2) :
    ∃ i I j, L = i :: (I ++ [j]) ∧ I.length = k := by
  obtain _ | ⟨i, L⟩ := L
  · simp at h
  obtain ⟨I, j, rfl⟩ := List.eq_nil_or_concat' L |>.resolve_left (by rintro rfl; simp at h)
  exact ⟨i, I, j, rfl, by simpa using h⟩

theorem IsNoncrossing.closeUp {k : ℕ} {z : Word N → ℂ} (h : IsNoncrossing k z) :
    IsNoncrossing (k + 2) (closeUp z) := by
  induction h with
  | unit =>
    refine ((unit.single le_rfl).dup one_pos).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [closeUp_ends, List.length_eq_zero_iff.1 hI]
    simp [eq_comm]
  | zero =>
    refine zero.congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp [closeUp_ends]
  | @single k x z hx _ ih =>
    refine (ih.single (x := x + 1) (by omega)).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [closeUp_ends, single_cons, single_prefix _ (by omega)]
    simp only [closeUp_ends]
    split_ifs
    · rfl
    · exact (congrFun (map_zero (singleL x)) I).symm
  | @dup k x z hx _ ih =>
    refine (ih.dup (x := x + 1) (by omega)).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [closeUp_ends, dup_cons, dup_prefix _ (by omega)]
    simp only [closeUp_ends]
    split_ifs
    · rfl
    · exact (congrFun (map_zero (dupL x)) I).symm
  | add _ _ h h' =>
    refine (h.add h').congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp only [closeUp_ends, Pi.add_apply]
    split_ifs <;> simp
  | smul c _ h =>
    refine (h.smul c).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp only [closeUp_ends, Pi.smul_apply]
    split_ifs <;> simp
  | congr _ h ih =>
    refine ih.congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [closeUp_ends, closeUp_ends, h I hI]

theorem IsNoncrossing.cyclicDup {k : ℕ} {z : Word N → ℂ} (h : IsNoncrossing k z) (hk : k ≠ 0) :
    IsNoncrossing (k + 1) (cyclicDup z) := by
  induction h with
  | unit => exact absurd rfl hk
  | @zero k =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine zero.congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp [cyclicDup_ends]
  | @single k x z hx h ih =>
    obtain _ | x := x
    · refine h.closeUp.congr fun L hL => ?_
      obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
      rw [closeUp_ends, cyclicDup_ends, single_zero]
    refine ((ih (by omega)).single (x := x + 1) (by omega)).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [cyclicDup_ends, single_cons, single_cons, single_prefix _ (by omega)]
    simp only [cyclicDup_ends]
    split_ifs
    · rfl
    · exact (congrFun (map_zero (singleL x)) I).symm
  | @dup k x z hx _ ih =>
    obtain _ | x := x
    · refine ((ih (by omega)).dup (x := 0) (by omega)).congr fun L hL => ?_
      obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
      obtain _ | ⟨i', I⟩ := I
      · simp at hI; omega
      rw [cyclicDup_ends, List.cons_append, dup_zero, dup_zero, cyclicDup_ends]
      split_ifs <;> rfl
    refine ((ih (by omega)).dup (x := x + 1) (by omega)).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [cyclicDup_ends, dup_cons, dup_cons, dup_prefix _ (by omega)]
    simp only [cyclicDup_ends]
    split_ifs
    · rfl
    · exact (congrFun (map_zero (dupL x)) I).symm
  | @add k _ _ _ _ h h' =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ((h hk).add (h' hk)).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp only [cyclicDup_ends, Pi.add_apply]
    split_ifs <;> simp
  | @smul k _ c _ h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine ((h hk).smul c).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, -⟩ := exists_ends hL
    simp only [cyclicDup_ends, Pi.smul_apply]
    split_ifs <;> simp
  | @congr k _ _ _ h ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    refine (ih hk).congr fun L hL => ?_
    obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
    rw [cyclicDup_ends, cyclicDup_ends, h (i :: I) (by simp [hI])]

theorem exists_orthogonal_split (k : ℕ) (z : Word N → ℂ) : ∃ q, IsNoncrossing k q ∧
    ∀ f, IsNoncrossing k f → pair k f (z - q) = 0 := by
  let V := EuclideanSpace ℂ (words N k)
  let ext : V → Word N → ℂ := fun x I => if h : I ∈ words N k then x ⟨I, h⟩ else 0
  have hext : ∀ (f : Word N → ℂ) I, I.length = k →
      ext (WithLp.toLp 2 fun I => f I) I = f I := fun f I hI => by
    simp [ext, mem_words.2 hI]
  let U : Submodule ℂ V :=
    { carrier := {x | IsNoncrossing k (ext x)}
      zero_mem' := IsNoncrossing.zero.congr fun I _ => by simp [ext]
      add_mem' := fun hx hy => (hx.add hy).congr fun I hI => by
        simp only [ext, Pi.add_apply, mem_words.2 hI, dite_true]; rfl
      smul_mem' := fun c _ hx => (hx.smul c).congr fun I hI => by
        simp only [ext, Pi.smul_apply, mem_words.2 hI, dite_true]; rfl }
  obtain ⟨x, hx, hxz⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := U)
    (WithLp.toLp 2 fun I => z I)
  refine ⟨ext x, hx, fun f hf => ?_⟩
  have hmem : (WithLp.toLp 2 fun I : words N k => star (f I) : V) ∈ U :=
    hf.conj.congr fun I hI => hext (fun I => star (f I)) I hI
  have := (Submodule.mem_orthogonal U _).1 hxz _ hmem
  rw [PiLp.inner_apply] at this
  rw [pair, ← Finset.sum_coe_sort, ← this]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [ext, Pi.sub_apply, I.2, dite_true, RCLike.inner_apply, mul_comm (f I)]
  exact congrArg ((z I - x I) * ·) (star_star (f I)).symm

theorem eq_zero_of_pair_conj {k : ℕ} {f : Word N → ℂ} (h : pair k (fun I => star (f I)) f = 0)
    {I : Word N} (hI : I.length = k) : f I = 0 := by
  have h' : ∑ I ∈ words N k, Complex.normSq (f I) = 0 := by
    have : ((∑ I ∈ words N k, Complex.normSq (f I) : ℝ) : ℂ) = 0 := by
      rw [← h, pair, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun I _ => Complex.normSq_eq_conj_mul_self
    exact_mod_cast this
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun I _ => Complex.normSq_nonneg _).1 h' I (mem_words.2 hI))

theorem pair_cyclicDup {k : ℕ} (f w : Word N → ℂ) :
    pair (k + 2) (cyclicDup f) w = pair (k + 1) f (merge 0 (MagicUnitary.rotate w)) := by
  rw [pair, pair, sum_words_succ (k + 1), sum_words_succ k]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MagicUnitary.sum_words_snoc, cyclicDup_ends, merge_zero, MagicUnitary.rotate]
  simp

structure IsCyclicallyHighest (k : ℕ) (w : Word N → ℂ) : Prop extends IsHighest k w where
  cyclic : MergeFree k 0 (MagicUnitary.rotate w)
  map_perm : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → w (I.map σ) = w I

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A}

theorem perm_coeff (σ : Equiv.Perm (Fin N)) {I J : Word N} (h : I.length = J.length) :
    (perm σ).coeff I J = if J.map σ = I then 1 else 0 := by
  induction I generalizing J with
  | nil => cases J <;> simp_all [coeff]
  | cons i I ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      rw [coeff, ih (by simpa using h)]
      by_cases h₁ : σ j = i <;> by_cases h₂ : J.map σ = I <;> simp [perm, h₁, h₂]

theorem exists_coeff_eq_eval (I J : Word N) : ∃ f : Poly N, M.coeff I J = M.eval f ∧
    ∀ σ, (perm σ).coeff I J = (perm σ).eval f := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil => exact ⟨1, by simp [coeff]⟩
    | cons => exact ⟨0, by simp [coeff]⟩
  | cons i I ih =>
    cases J with
    | nil => exact ⟨0, by simp [coeff]⟩
    | cons j J =>
      obtain ⟨f, hf, hf'⟩ := ih J
      exact ⟨FreeAlgebra.ι ℂ (i, j) * f, by simp [coeff, hf, eval], fun σ => by
        simp [coeff, hf', eval]⟩

theorem IsFixed.map_perm (hS : M.ContainsSym) {k : ℕ} {z : Word N → ℂ} (h : M.IsFixed k z)
    (σ : Equiv.Perm (Fin N)) {I : Word N} (hI : I.length = k) : z (I.map σ) = z I := by
  obtain ⟨φ, hφ⟩ := M.exists_point hS σ
  have hone : φ 1 = 1 := by simpa using hφ 1
  have hcoeff : ∀ I J, φ (M.coeff I J) = (perm σ).coeff I J := fun I J => by
    obtain ⟨f, hf, hf'⟩ := M.exists_coeff_eq_eval I J
    rw [hf, hφ, hf']
  have := congrArg φ (h (I.map σ) (by simpa using hI))
  rw [map_sum, map_smul, hone, smul_eq_mul, mul_one] at this
  rw [← this, Finset.sum_eq_single I]
  · simp [hcoeff, perm_coeff]
  · intro J hJ hJI
    have : J.map σ ≠ I.map σ := fun e => hJI (List.map_injective_iff.2 σ.injective e)
    simp [hcoeff, perm_coeff σ (by simp [hI, mem_words.1 hJ] : (I.map σ).length = J.length), this]
  · exact fun h => absurd (mem_words.2 hI) h

theorem IsFixed.isCyclicallyHighest (hS : M.ContainsSym) {k : ℕ} {w : Word N → ℂ}
    (hw : M.IsFixed k w) (horth : ∀ f, IsNoncrossing k f → pair k f w = 0)
    (hlow : ∀ j < k, ∀ y, M.IsFixed j y → IsNoncrossing j y) : IsCyclicallyHighest k w where
  capFree x hx I hI := by
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    refine eq_zero_of_pair_conj (k := k) ?_ (by omega)
    have hf := (hlow k (by omega) _ (hw.cap (x := x) (by omega))).conj.single (x := x) (by omega)
    rw [pair_comm, ← pair_single (by omega), pair_comm]
    exact horth _ hf
  mergeFree x hx I hI := by
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    refine eq_zero_of_pair_conj (k := k) ?_ (by omega)
    have hf := (hlow k (by omega) _ (hw.merge (x := x) (by omega))).conj.dup (x := x) (by omega)
    rw [pair_comm, ← pair_dup (by omega), pair_comm]
    exact horth _ hf
  cyclic I hI := by
    obtain _ | _ | k := k
    · omega
    · simp [List.length_eq_zero_iff.1 (show I.length = 0 by omega)]
    refine eq_zero_of_pair_conj (k := k + 1) ?_ (by omega)
    rw [← pair_cyclicDup]
    exact horth _ ((hlow (k + 1) (by omega) _ (hw.rotate.merge (by omega))).conj.cyclicDup
      (by omega))
  map_perm σ I hI := hw.map_perm hS σ hI

theorem _root_.MaxQSub.General.IsNoncrossing.isFixed (M : MagicUnitary N A) {k : ℕ}
    {z : Word N → ℂ} (h : IsNoncrossing k z) : M.IsFixed k z := by
  induction h with
  | unit =>
    intro I hI
    rw [List.length_eq_zero_iff.1 hI, sum_words_zero]
    simp [coeff]
  | zero => exact fun I _ => by simp
  | single hx _ ih => exact ih.single hx
  | dup hx _ ih => exact ih.dup hx
  | add _ _ h h' => exact h.add h'
  | smul c _ h => exact h.smul c
  | congr _ h ih => exact ih.congr h

theorem IsFirstDifference.exists_split (hS : M.ContainsSym) {k : ℕ} {z : Word N → ℂ}
    (h : M.IsFirstDifference k z) : ∃ w, M.IsFixed k w ∧ IsNoncrossing k (z - w) ∧
      (∃ I, I.length = k ∧ w I ≠ 0) ∧ (∀ f, IsNoncrossing k f → pair k f w = 0) ∧
      IsCyclicallyHighest k w := by
  obtain ⟨q, hq, horth⟩ := exists_orthogonal_split k z
  have hw := h.fixed.sub (hq.isFixed M)
  refine ⟨z - q, hw, by simpa using hq, ?_, horth, hw.isCyclicallyHighest hS horth
    fun j hj y hy => isNoncrossing_iff.2 (h.lower j hj y hy)⟩
  by_contra hzero
  push Not at hzero
  exact h.not_free (hq.congr fun I hI => sub_eq_zero.1 (hzero I hI)).isFree

theorem noncrossingSpace_le_fixedSpace (k : ℕ) : noncrossingSpace N k ≤ M.fixedSpace k :=
  fun _ ⟨hy, hy'⟩ => ⟨hy.isFixed M, hy'⟩

theorem IsFirstDifference.fixedSpace_eq {k r : ℕ} {z : Word N → ℂ}
    (hz : M.IsFirstDifference k z) (hr : r < k) : M.fixedSpace r = noncrossingSpace N r :=
  le_antisymm (fun y ⟨hy, hy'⟩ => ⟨isNoncrossing_iff.2 (hz.lower r hr y hy), hy'⟩)
    (M.noncrossingSpace_le_fixedSpace r)

end MagicUnitary

end MaxQSub.General
