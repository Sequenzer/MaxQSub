import MaxQSub.General.Statement

namespace MaxQSub.General

variable {N : ℕ}

abbrev Word (N : ℕ) := List (Fin N)

def words (N : ℕ) : ℕ → Finset (Word N)
  | 0 => {[]}
  | r + 1 => Finset.univ.biUnion fun a => (words N r).map ⟨List.cons a, List.cons_injective⟩

theorem mem_words {r : ℕ} {I : Word N} : I ∈ words N r ↔ I.length = r := by
  induction r generalizing I with
  | zero => simp [words]
  | succ r ih => cases I <;> simp [words, ih]

theorem sum_words_zero {E : Type*} [AddCommMonoid E] (f : Word N → E) :
    ∑ I ∈ words N 0, f I = f [] := by simp [words]

theorem sum_words_succ {E : Type*} [AddCommMonoid E] (r : ℕ) (f : Word N → E) :
    ∑ I ∈ words N (r + 1), f I = ∑ a, ∑ I ∈ words N r, f (a :: I) := by
  rw [words, Finset.sum_biUnion]
  · simp
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    rintro _ ⟨I, -, rfl⟩ J - h
    exact hab (List.cons.inj h).1.symm

theorem sum_words_add {E : Type*} [AddCommMonoid E] (r s : ℕ) (f : Word N → E) :
    ∑ I ∈ words N (r + s), f I = ∑ I ∈ words N r, ∑ J ∈ words N s, f (I ++ J) := by
  induction r generalizing f with
  | zero => simp [sum_words_zero]
  | succ r ih =>
    rw [Nat.add_right_comm, sum_words_succ, sum_words_succ]
    exact Finset.sum_congr rfl fun a _ => ih fun I => f (a :: I)

theorem sum_words_reverse {E : Type*} [AddCommMonoid E] (r : ℕ) (f : Word N → E) :
    ∑ I ∈ words N r, f I.reverse = ∑ I ∈ words N r, f I :=
  Finset.sum_nbij' List.reverse List.reverse (by simp [mem_words]) (by simp [mem_words])
    (by simp) (by simp) (by simp)

theorem sum_words_ends {E : Type*} [AddCommMonoid E] (n : ℕ) (f : Word N → E) :
    ∑ K ∈ words N (n + 2), f K = ∑ i, ∑ l, ∑ J ∈ words N n, f (i :: (J ++ [l])) := by
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_words_add n 1, Finset.sum_comm]
  simp [sum_words_succ, sum_words_zero]

theorem sum_words_three {E : Type*} [AddCommMonoid E] (f : Word N → E) :
    ∑ J ∈ words N 3, f J = ∑ j₁, ∑ j₂, ∑ j₃, f [j₁, j₂, j₃] := by
  simp [sum_words_succ, sum_words_zero]

end MaxQSub.General
