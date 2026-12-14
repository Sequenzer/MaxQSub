import MaxQSub.General.Free

namespace MaxQSub.General

variable {N : ℕ}

def pair (r : ℕ) (w v : Word N → ℂ) : ℂ := ∑ I ∈ words N r, w I * v I

theorem pair_congr {r : ℕ} {w w' v v' : Word N → ℂ} (hw : ∀ I, I.length = r → w I = w' I)
    (hv : ∀ I, I.length = r → v I = v' I) : pair r w v = pair r w' v' :=
  Finset.sum_congr rfl fun I hI => by rw [hw I (mem_words.1 hI), hv I (mem_words.1 hI)]

theorem pair_comm (r : ℕ) (w v : Word N → ℂ) : pair r w v = pair r v w :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pair_zero_left (r : ℕ) (w : Word N → ℂ) : pair r (fun _ => 0) w = 0 := by simp [pair]

theorem pair_single {b x : ℕ} (hx : x ≤ b) (w v : Word N → ℂ) :
    pair (b + 1) w (single x v) = pair b (cap x w) v := by
  induction x generalizing b w v with
  | zero =>
    simp only [pair, sum_words_succ, single_zero, cap_zero, Finset.sum_mul]
    exact Finset.sum_comm
  | succ x ih =>
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine (sum_words_succ (b + 1) _).trans (.trans ?_ (sum_words_succ b _).symm)
    exact Finset.sum_congr rfl fun a _ =>
      ih (b := b) (by omega) (fun I => w (a :: I)) fun I => v (a :: I)

theorem pair_dup {b x : ℕ} (hx : x < b) (w v : Word N → ℂ) :
    pair (b + 1) w (dup x v) = pair b (merge x w) v := by
  induction x generalizing b w v with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    simp only [pair, sum_words_succ, dup_zero, merge_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp
  | succ x ih =>
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine (sum_words_succ (b + 1) _).trans (.trans ?_ (sum_words_succ b _).symm)
    exact Finset.sum_congr rfl fun a _ =>
      ih (b := b) (by omega) (fun I => w (a :: I)) fun I => v (a :: I)

def CapFree (r x : ℕ) (v : Word N → ℂ) : Prop := ∀ I, I.length + 1 = r → cap x v I = 0

def MergeFree (r x : ℕ) (v : Word N → ℂ) : Prop := ∀ I, I.length + 1 = r → merge x v I = 0

structure IsHighest (r : ℕ) (v : Word N → ℂ) : Prop where
  capFree : ∀ x, x < r → CapFree r x v
  mergeFree : ∀ x, x + 1 < r → MergeFree r x v

end MaxQSub.General
