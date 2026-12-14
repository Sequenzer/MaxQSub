import MaxQSub.General.Words

namespace MaxQSub.General

variable {N : ℕ} {E : Type*} [AddCommGroup E]

def cap : ℕ → (Word N → E) → Word N → E
  | 0, T, I => ∑ a, T (a :: I)
  | _ + 1, _, [] => 0
  | x + 1, T, i :: I => cap x (fun J => T (i :: J)) I

def single : ℕ → (Word N → E) → Word N → E
  | _, _, [] => 0
  | 0, T, _ :: I => T I
  | x + 1, T, i :: I => single x (fun J => T (i :: J)) I

def merge : ℕ → (Word N → E) → Word N → E
  | _, _, [] => 0
  | 0, T, i :: I => T (i :: i :: I)
  | x + 1, T, i :: I => merge x (fun J => T (i :: J)) I

def dup : ℕ → (Word N → E) → Word N → E
  | 0, T, i :: j :: I => if i = j then T (i :: I) else 0
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | x + 1, T, i :: I => dup x (fun J => T (i :: J)) I

@[simp] theorem cap_nil (x : ℕ) (T : Word N → E) : cap (x + 1) T [] = 0 := rfl
@[simp] theorem single_nil (x : ℕ) (T : Word N → E) : single x T [] = 0 := by cases x <;> rfl
@[simp] theorem merge_nil (x : ℕ) (T : Word N → E) : merge x T [] = 0 := by cases x <;> rfl
@[simp] theorem dup_nil (x : ℕ) (T : Word N → E) : dup x T [] = 0 := by cases x <;> rfl

@[simp] theorem cap_zero (T : Word N → E) (I : Word N) : cap 0 T I = ∑ a, T (a :: I) := rfl
@[simp] theorem cap_cons (x : ℕ) (T : Word N → E) (i : Fin N) (I : Word N) :
    cap (x + 1) T (i :: I) = cap x (fun J => T (i :: J)) I := rfl
@[simp] theorem single_zero (T : Word N → E) (i : Fin N) (I : Word N) :
    single 0 T (i :: I) = T I := rfl
@[simp] theorem single_cons (x : ℕ) (T : Word N → E) (i : Fin N) (I : Word N) :
    single (x + 1) T (i :: I) = single x (fun J => T (i :: J)) I := rfl
@[simp] theorem merge_zero (T : Word N → E) (i : Fin N) (I : Word N) :
    merge 0 T (i :: I) = T (i :: i :: I) := rfl
@[simp] theorem merge_cons (x : ℕ) (T : Word N → E) (i : Fin N) (I : Word N) :
    merge (x + 1) T (i :: I) = merge x (fun J => T (i :: J)) I := rfl
@[simp] theorem dup_singleton (T : Word N → E) (i : Fin N) : dup 0 T [i] = 0 := rfl
@[simp] theorem dup_zero (T : Word N → E) (i j : Fin N) (I : Word N) :
    dup 0 T (i :: j :: I) = if i = j then T (i :: I) else 0 := rfl
@[simp] theorem dup_cons (x : ℕ) (T : Word N → E) (i : Fin N) (I : Word N) :
    dup (x + 1) T (i :: I) = dup x (fun J => T (i :: J)) I := rfl

section Linear

variable [Module ℂ E] {F : Type*} [AddCommGroup F] [Module ℂ F] (L : E →ₗ[ℂ] F)

theorem map_cap (x : ℕ) (T : Word N → E) (I : Word N) :
    L (cap x T I) = cap x (fun J => L (T J)) I := by
  induction x generalizing T I with
  | zero => simp
  | succ x ih => cases I <;> simp [ih]

theorem map_single (x : ℕ) (T : Word N → E) (I : Word N) :
    L (single x T I) = single x (fun J => L (T J)) I := by
  induction x generalizing T I with
  | zero => cases I <;> simp
  | succ x ih => cases I <;> simp [ih]

theorem map_merge (x : ℕ) (T : Word N → E) (I : Word N) :
    L (merge x T I) = merge x (fun J => L (T J)) I := by
  induction x generalizing T I with
  | zero => cases I <;> simp
  | succ x ih => cases I <;> simp [ih]

theorem map_dup (x : ℕ) (T : Word N → E) (I : Word N) :
    L (dup x T I) = dup x (fun J => L (T J)) I := by
  induction x generalizing T I with
  | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp [apply_ite L]
  | succ x ih => cases I <;> simp [ih]

end Linear

section Additive

variable [Module ℂ E]

def capL (x : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E where
  toFun := cap x
  map_add' T S := by
    funext I
    induction x generalizing T S I with
    | zero => simp [Finset.sum_add_distrib]
    | succ x ih => cases I <;> simp_all [Pi.add_def]
  map_smul' c T := by
    funext I
    induction x generalizing T I with
    | zero => simp [Finset.smul_sum]
    | succ x ih => cases I <;> simp_all [Pi.smul_def]

def singleL (x : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E where
  toFun := single x
  map_add' T S := by
    funext I
    induction x generalizing T S I with
    | zero => cases I <;> simp
    | succ x ih => cases I <;> simp_all [Pi.add_def]
  map_smul' c T := by
    funext I
    induction x generalizing T I with
    | zero => cases I <;> simp
    | succ x ih => cases I <;> simp_all [Pi.smul_def]

def mergeL (x : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E where
  toFun := merge x
  map_add' T S := by
    funext I
    induction x generalizing T S I with
    | zero => cases I <;> simp
    | succ x ih => cases I <;> simp_all [Pi.add_def]
  map_smul' c T := by
    funext I
    induction x generalizing T I with
    | zero => cases I <;> simp
    | succ x ih => cases I <;> simp_all [Pi.smul_def]

def dupL (x : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E where
  toFun := dup x
  map_add' T S := by
    funext I
    induction x generalizing T S I with
    | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp [ite_add_ite]
    | succ x ih => cases I <;> simp_all [Pi.add_def]
  map_smul' c T := by
    funext I
    induction x generalizing T I with
    | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp
    | succ x ih => cases I <;> simp_all [Pi.smul_def]

theorem single_sum {ι : Type*} (s : Finset ι) (T : ι → Word N → E) (x : ℕ) (I : Word N) :
    single x (fun J => ∑ t ∈ s, T t J) I = ∑ t ∈ s, single x (T t) I := by
  simpa [singleL, Finset.sum_fn] using congrFun (map_sum (singleL x) T s) I

theorem dup_sum {ι : Type*} (s : Finset ι) (T : ι → Word N → E) (x : ℕ) (I : Word N) :
    dup x (fun J => ∑ t ∈ s, T t J) I = ∑ t ∈ s, dup x (T t) I := by
  simpa [dupL, Finset.sum_fn] using congrFun (map_sum (dupL x) T s) I

theorem cap_zero_fun (x : ℕ) (I : Word N) : cap x (fun _ => (0 : E)) I = 0 :=
  congrFun (map_zero (capL x)) I

theorem merge_zero_fun (x : ℕ) (I : Word N) : merge x (fun _ => (0 : E)) I = 0 :=
  congrFun (map_zero (mergeL x)) I

end Additive

section Congruence

variable {T S : Word N → E}

theorem cap_congr {b x : ℕ} (hx : x ≤ b) (h : ∀ J, J.length = b + 1 → T J = S J) {I : Word N}
    (hI : I.length = b) : cap x T I = cap x S I := by
  induction x generalizing T S I b with
  | zero => exact Finset.sum_congr rfl fun a _ => h _ (by simp [hI])
  | succ x ih =>
    cases I with
    | nil => simp
    | cons i I =>
      obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      exact ih (b := b) (by omega) (fun J hJ => h _ (by simp [hJ])) (by simpa using hI)

theorem merge_congr {b x : ℕ} (hx : x < b) (h : ∀ J, J.length = b + 1 → T J = S J) {I : Word N}
    (hI : I.length = b) : merge x T I = merge x S I := by
  induction x generalizing T S I b with
  | zero => cases I <;> simp_all
  | succ x ih =>
    cases I with
    | nil => simp
    | cons i I =>
      obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      exact ih (b := b) (by omega) (fun J hJ => h _ (by simp [hJ])) (by simpa using hI)

theorem single_congr {b x : ℕ} (h : ∀ J, J.length = b → T J = S J) {I : Word N}
    (hI : I.length = b + 1) : single x T I = single x S I := by
  induction x generalizing T S I b with
  | zero => cases I <;> simp_all
  | succ x ih =>
    rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩
    · simp
    · simp
    · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by simp at hI; omega⟩
      exact ih (b := b) (fun J hJ => h _ (by simp [hJ])) (by simpa using hI)

theorem dup_congr {b x : ℕ} (h : ∀ J, J.length = b → T J = S J) {I : Word N}
    (hI : I.length = b + 1) : dup x T I = dup x S I := by
  induction x generalizing T S I b with
  | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp_all
  | succ x ih =>
    rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩
    · simp
    · simp
    · obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by simp at hI; omega⟩
      exact ih (b := b) (fun J hJ => h _ (by simp [hJ])) (by simpa using hI)

end Congruence

section Relations

variable (T : Word N → E) (I : Word N)

theorem cap_single_self [Module ℂ E] {x : ℕ} (h : x ≤ I.length) : cap x (single x T) I = (N : ℂ) • T I := by
  induction x generalizing T I with
  | zero => simp [Nat.cast_smul_eq_nsmul]
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem cap_single_of_le [Module ℂ E] {x y : ℕ} (h : x ≤ y) :
    cap x (single (y + 1) T) I = single y (cap x T) I := by
  induction x generalizing T I y with
  | zero =>
    exact (single_sum Finset.univ (fun a J => T (a :: J)) y I).symm
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem cap_single_of_ge {x y : ℕ} (h : y ≤ x) :
    cap (x + 1) (single y T) I = single y (cap x T) I := by
  induction y generalizing T I x with
  | zero => cases I <;> simp
  | succ y ih =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem cap_dup_self {x : ℕ} (h : x < I.length) : cap x (dup x T) I = T I := by
  induction x generalizing T I with
  | zero =>
    cases I with
    | nil => simp at h
    | cons i I => simp
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem cap_dup_succ {x : ℕ} (h : x < I.length) : cap (x + 1) (dup x T) I = T I := by
  induction x generalizing T I with
  | zero =>
    cases I with
    | nil => simp at h
    | cons i I => simp
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem cap_dup_of_le [Module ℂ E] {x y : ℕ} (h : x ≤ y) :
    cap x (dup (y + 1) T) I = dup y (cap x T) I := by
  induction x generalizing T I y with
  | zero =>
    exact (dup_sum Finset.univ (fun a J => T (a :: J)) y I).symm
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem cap_dup_of_gt [Module ℂ E] {x y : ℕ} (h : y < x) :
    cap (x + 1) (dup y T) I = dup y (cap x T) I := by
  induction y generalizing T I x with
  | zero =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩
    · simp
    · simp
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij, cap_zero_fun]
  | succ y ih =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem merge_single_self {x : ℕ} (h : x < I.length) : merge x (single x T) I = T I := by
  induction x generalizing T I with
  | zero => cases I <;> simp_all
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem merge_single_succ {x : ℕ} (h : x < I.length) : merge x (single (x + 1) T) I = T I := by
  induction x generalizing T I with
  | zero => cases I <;> simp_all
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem merge_single_of_ge {x y : ℕ} (h : y ≤ x) :
    merge (x + 1) (single y T) I = single y (merge x T) I := by
  induction y generalizing T I x with
  | zero => cases I <;> simp
  | succ y ih =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem merge_single_of_lt {x y : ℕ} (h : x < y) :
    merge x (single (y + 1) T) I = single y (merge x T) I := by
  induction x generalizing T I y with
  | zero =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I <;> simp
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem merge_dup_self {x : ℕ} (h : x < I.length) : merge x (dup x T) I = T I := by
  induction x generalizing T I with
  | zero => cases I <;> simp_all
  | succ x ih =>
    cases I with
    | nil => simp at h
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by simpa using h)

theorem merge_dup_succ_left (x : ℕ) : merge (x + 1) (dup x T) I = dup x (merge x T) I := by
  induction x generalizing T I with
  | zero =>
    rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩
    · simp
    · simp
    · by_cases h : i = j <;> simp [h]
  | succ x ih =>
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I

theorem merge_dup_succ_right (x : ℕ) : merge x (dup (x + 1) T) I = dup x (merge x T) I := by
  induction x generalizing T I with
  | zero => rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩ <;> simp
  | succ x ih =>
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I

theorem merge_dup_of_gt [Module ℂ E] {x y : ℕ} (h : y < x) :
    merge (x + 1) (dup y T) I = dup y (merge x T) I := by
  induction y generalizing T I x with
  | zero =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    rcases I with _ | ⟨i, _ | ⟨j, I⟩⟩
    · simp
    · simp
    · by_cases hij : i = j
      · simp [hij]
      · simp [hij, merge_zero_fun]
  | succ y ih =>
    obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

theorem merge_dup_of_lt {x y : ℕ} (h : x < y) :
    merge x (dup (y + 1) T) I = dup y (merge x T) I := by
  induction x generalizing T I y with
  | zero =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I <;> simp
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => simp
    | cons i I => simpa using ih (fun J => T (i :: J)) I (by omega)

end Relations

theorem cap_sum {E ι : Type*} [AddCommGroup E] [Module ℂ E] (s : Finset ι) (T : ι → Word N → E)
    (x : ℕ) (I : Word N) : cap x (fun J => ∑ t ∈ s, T t J) I = ∑ t ∈ s, cap x (T t) I := by
  simpa [capL, Finset.sum_fn] using congrFun (map_sum (capL x) T s) I

theorem merge_sum {E ι : Type*} [AddCommGroup E] [Module ℂ E] (s : Finset ι) (T : ι → Word N → E)
    (x : ℕ) (I : Word N) : merge x (fun J => ∑ t ∈ s, T t J) I = ∑ t ∈ s, merge x (T t) I := by
  simpa [mergeL, Finset.sum_fn] using congrFun (map_sum (mergeL x) T s) I

section Lower

theorem merge_cap_of_lt {x y : ℕ} (h : x < y) (T : Word N → E) (I : Word N) :
    merge x (cap (y + 1) T) I = cap y (merge x T) I := by
  induction x generalizing y T I with
  | zero =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I <;> rfl
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => rfl
    | cons i I => exact ih (by omega) _ I

theorem merge_merge_of_le {x y : ℕ} (h : x ≤ y) (T : Word N → E) (I : Word N) :
    merge x (merge (y + 1) T) I = merge y (merge x T) I := by
  induction x generalizing y T I with
  | zero => cases y <;> cases I <;> rfl
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => rfl
    | cons i I => exact ih (by omega) _ I

def lower (i : ℕ) (T : Word N → E) : Word N → E :=
  if i % 2 = 0 then cap (i / 2) T else merge (i / 2) T

@[simp] theorem lower_even (x : ℕ) (T : Word N → E) : lower (2 * x) T = cap x T := by simp [lower]

@[simp] theorem lower_odd (x : ℕ) (T : Word N → E) : lower (2 * x + 1) T = merge x T := by
  simp [lower, show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]

theorem lower_congr {T S : Word N → E} {i m : ℕ} (hi : i < 2 * m + 1)
    (h : ∀ J, J.length = m + 1 → T J = S J) {I : Word N} (hI : I.length = m) :
    lower i T I = lower i S I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using cap_congr (by omega) h hI
  · simpa using merge_congr (by omega) h hI

def IsKilled (q n : ℕ) (T : Word N → E) : Prop :=
  ∀ i < q, ∀ I, I.length + 1 = n → lower i T I = 0

variable [Module ℂ E]

theorem cap_cap_of_le {x y : ℕ} (h : x ≤ y) (T : Word N → E) (I : Word N) :
    cap x (cap (y + 1) T) I = cap y (cap x T) I := by
  induction x generalizing y T I with
  | zero => exact (cap_sum _ _ y I).symm
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => rfl
    | cons i I => exact ih (by omega) _ I

theorem cap_merge_of_le {x y : ℕ} (h : x ≤ y) (T : Word N → E) (I : Word N) :
    cap x (merge (y + 1) T) I = merge y (cap x T) I := by
  induction x generalizing y T I with
  | zero => exact (merge_sum _ _ y I).symm
  | succ x ih =>
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases I with
    | nil => rfl
    | cons i I => exact ih (by omega) _ I

theorem lower_lower {i j : ℕ} (h : i ≤ j) (T : Word N → E) (I : Word N) :
    lower i (lower (j + 2) T) I = lower j (lower i T) I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨y, rfl | rfl⟩ := j.even_or_odd'
  · simpa [show 2 * y + 2 = 2 * (y + 1) by ring] using cap_cap_of_le (by omega) T I
  · simpa [show 2 * y + 1 + 2 = 2 * (y + 1) + 1 by ring] using cap_merge_of_le (by omega) T I
  · simpa [show 2 * y + 2 = 2 * (y + 1) by ring] using merge_cap_of_lt (by omega) T I
  · simpa [show 2 * y + 1 + 2 = 2 * (y + 1) + 1 by ring] using merge_merge_of_le (by omega) T I

def lowerL (i : ℕ) : (Word N → E) →ₗ[ℂ] Word N → E :=
  if i % 2 = 0 then capL (i / 2) else mergeL (i / 2)

theorem lowerL_apply (i : ℕ) (T : Word N → E) : lowerL i T = lower i T := by
  unfold lowerL lower
  split_ifs <;> rfl

theorem lower_sum {ι : Type*} (s : Finset ι) (T : ι → Word N → E) (i : ℕ) (I : Word N) :
    lower i (fun J => ∑ t ∈ s, T t J) I = ∑ t ∈ s, lower i (T t) I := by
  simpa [lowerL_apply, Finset.sum_fn] using congrFun (map_sum (lowerL i) T s) I

theorem lower_smul (c : ℂ) (T : Word N → E) (i : ℕ) (I : Word N) :
    lower i (fun J => c • T J) I = c • lower i T I := by
  rw [← lowerL_apply, ← lowerL_apply]
  exact congrFun (map_smul (lowerL i) c T) I

theorem lower_eq_zero {T : Word N → E} {i m : ℕ} (hi : i < 2 * m + 1)
    (h : ∀ J, J.length = m + 1 → T J = 0) {I : Word N} (hI : I.length = m) :
    lower i T I = 0 := by
  rw [lower_congr (S := fun _ => 0) hi h hI, lower]
  split_ifs
  exacts [cap_zero_fun _ I, merge_zero_fun _ I]

end Lower

end MaxQSub.General
