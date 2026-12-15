import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

namespace MaxQSub

variable {A : Type*} [CStarAlgebra A]

theorem sum_sum_star_mul_self_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → κ → A) (h : ∑ i, ∑ j, star (x i j) * x i j = 0) (i : ι) (j : κ) : x i j = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => star_mul_self_nonneg (x k l)).1 h i (Finset.mem_univ i)
  exact star_mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    star_mul_self_nonneg (x i l)).1 hrow j (Finset.mem_univ j))

theorem mul_eq_zero_of_sum_eq_one {ι : Type*} [Fintype ι] {p : ι → A}
    (hp : ∀ i, IsStarProjection (p i)) (hs : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) :
    p i * p j = 0 := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hsq : ∀ k, star (p k * p j) * (p k * p j) = p j * p k * p j := by
    intro k
    rw [star_mul, (hp k).isSelfAdjoint.star_eq, (hp j).isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (p k), (hp k).isIdempotentElem.eq, ← mul_assoc]
  have hrest : ∑ k ∈ Finset.univ.erase j, p k = 1 - p j :=
    eq_sub_of_add_eq' ((Finset.add_sum_erase _ _ (Finset.mem_univ j)).trans hs)
  have key : ∑ k ∈ Finset.univ.erase j, star (p k * p j) * (p k * p j) = 0 := by
    simp_rw [hsq, ← Finset.sum_mul, ← Finset.mul_sum, hrest, mul_sub, mul_one,
      (hp j).isIdempotentElem.eq, sub_self, zero_mul]
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (p k * p j))).1 key i
    (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
  exact star_mul_self_eq_zero.1 this

structure MagicUnitary (A : Type*) [CStarAlgebra A] where
  u : Fin 6 → Fin 6 → A
  proj : ∀ i j, IsStarProjection (u i j)
  row : ∀ i, ∑ j, u i j = 1
  col : ∀ j, ∑ i, u i j = 1

namespace MagicUnitary

variable (M : MagicUnitary A)

theorem idem (i j : Fin 6) : M.u i j * M.u i j = M.u i j := (M.proj i j).isIdempotentElem.eq

theorem star_u (i j : Fin 6) : star (M.u i j) = M.u i j := (M.proj i j).isSelfAdjoint.star_eq

theorem row_orth (i : Fin 6) {j k : Fin 6} (h : j ≠ k) : M.u i j * M.u i k = 0 :=
  mul_eq_zero_of_sum_eq_one (fun j => M.proj i j) (M.row i) h

theorem col_orth (j : Fin 6) {i k : Fin 6} (h : i ≠ k) : M.u i j * M.u k j = 0 :=
  mul_eq_zero_of_sum_eq_one (fun i => M.proj i j) (M.col j) h

def mono (l : List (Fin 6 × Fin 6)) : A := (l.map fun x => M.u x.1 x.2).prod

def relabel (σ τ : Equiv.Perm (Fin 6)) (l : List (Fin 6 × Fin 6)) : List (Fin 6 × Fin 6) :=
  l.map fun x => (σ x.1, τ x.2)

def Symmetric : Prop := ∀ l, M.mono l = 0 → ∀ σ τ, M.mono (relabel σ τ l) = 0

theorem star_mono (l : List (Fin 6 × Fin 6)) : star (M.mono l) = M.mono l.reverse := by
  induction l with
  | nil => simp [mono]
  | cons x l ih =>
    simp only [mono, List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
      List.prod_append, star_mul, star_u] at ih ⊢
    simp [ih]

theorem mono_reverse_eq_zero {l : List (Fin 6 × Fin 6)} (h : M.mono l = 0) :
    M.mono l.reverse = 0 := by
  rw [← star_mono, h, star_zero]

def transpose : MagicUnitary A where
  u i j := M.u j i
  proj i j := M.proj j i
  row := M.col
  col := M.row

theorem mono_transpose (l : List (Fin 6 × Fin 6)) :
    M.transpose.mono l = M.mono (l.map Prod.swap) := by
  simp [mono, transpose, Function.comp_def]

theorem symmetric_transpose (hM : M.Symmetric) : M.transpose.Symmetric := by
  intro l hl σ τ
  rw [mono_transpose] at hl ⊢
  simpa [relabel, Function.comp_def] using hM _ hl τ σ

end MagicUnitary

def perm (σ : Equiv.Perm (Fin 6)) : MagicUnitary ℂ where
  u i j := if σ j = i then 1 else 0
  proj i j := by split_ifs <;> constructor <;> simp [IsIdempotentElem, IsSelfAdjoint]
  row i := by simp [← Equiv.eq_symm_apply]
  col j := by simp

end MaxQSub
