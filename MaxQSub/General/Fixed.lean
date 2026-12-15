import MaxQSub.General.Free
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace MaxQSub.General

open scoped ComplexOrder

variable {N : ℕ} {A : Type*} [CStarAlgebra A]

namespace MagicUnitary

variable (M : MagicUnitary N A)

def coeff : Word N → Word N → A
  | [], [] => 1
  | i :: I, j :: J => M.u i j * coeff I J
  | _, _ => 0

def character : A := ∑ a, M.u a a

def IsFixed (k : ℕ) (z : Word N → ℂ) : Prop :=
  ∀ I, I.length = k → ∑ J ∈ words N k, z J • M.coeff I J = z I • 1

def fixedSpace (k : ℕ) : Submodule ℂ (Word N → ℂ) where
  carrier := {z | M.IsFixed k z ∧ ∀ I, I.length ≠ k → z I = 0}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ =>
    ⟨fun I hI => by simp [add_smul, Finset.sum_add_distrib, hx I hI, hy I hI],
      fun I hI => by simp [hx' I hI, hy' I hI]⟩
  smul_mem' := fun c _ ⟨hx, hx'⟩ =>
    ⟨fun I hI => by simp [mul_smul, ← Finset.smul_sum, hx I hI], fun I hI => by simp [hx' I hI]⟩

structure IsFirstDifference (k : ℕ) (z : Word N → ℂ) : Prop where
  fixed : M.IsFixed k z
  not_free : ¬ ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I []
  lower : ∀ j < k, ∀ y, M.IsFixed j y → ∃ T, IsFree 0 j T ∧ ∀ I, I.length = j → y I = T I []

structure SpectralState (x : ℝ) where
  φ : A →ₗ[ℂ] ℂ
  one : φ 1 = 1
  nonneg : ∀ f, 0 ≤ φ (star (M.eval f) * M.eval f)
  eigen : φ (star (M.character - (x : ℂ) • 1) * (M.character - (x : ℂ) • 1)) = 0

theorem eval_character : M.eval (∑ a, FreeAlgebra.ι ℂ (a, a)) = M.character := by
  simp [eval, character]

theorem exists_star (f : Poly N) :
    ∃ g, star (M.eval f) = M.eval g ∧ ∀ σ, star ((perm σ).eval f) = (perm σ).eval g := by
  induction f using FreeAlgebra.induction with
  | grade0 c => exact ⟨algebraMap ℂ _ (star c), by
      simp only [AlgHom.commutes, algebraMap_star_comm, implies_true, and_self]⟩
  | grade1 x => exact ⟨FreeAlgebra.ι ℂ x, by simp [eval, star_u], fun σ => by simp [eval, perm]⟩
  | mul f g hf hg =>
    obtain ⟨f', hf, hf'⟩ := hf
    obtain ⟨g', hg, hg'⟩ := hg
    exact ⟨g' * f', by simp [hf, hg], fun σ => by simp [← hf', ← hg', mul_comm]⟩
  | add f g hf hg =>
    obtain ⟨f', hf, hf'⟩ := hf
    obtain ⟨g', hg, hg'⟩ := hg
    exact ⟨f' + g', by simp [hf, hg], fun σ => by simp [← hf', ← hg']⟩

theorem exists_extend_eval (p : Poly N →ₗ[ℂ] ℂ)
    (hp : ∀ f, M.eval f = 0 → p f = 0) : ∃ ω : A →ₗ[ℂ] ℂ, ∀ f, ω (M.eval f) = p f := by
  let e : Poly N →ₗ[ℂ] A := M.eval.toLinearMap
  obtain ⟨ω, hω⟩ := LinearMap.exists_extend
    (((LinearMap.ker e).liftQ p hp) ∘ₗ e.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ω, fun f => ?_⟩
  have := LinearMap.congr_fun hω ⟨e f, LinearMap.mem_range_self e f⟩
  have hf : e.quotKerEquivRange.symm ⟨e f, LinearMap.mem_range_self e f⟩ =
      Submodule.Quotient.mk f := e.quotKerEquivRange.symm_apply_eq.2 rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hf] at this
  exact this

theorem exists_point (hS : M.ContainsSym) (σ : Equiv.Perm (Fin N)) :
    ∃ φ : A →ₗ[ℂ] ℂ, ∀ f, φ (M.eval f) = (perm σ).eval f :=
  M.exists_extend_eval (perm σ).eval.toLinearMap fun f hf => hS f hf σ

theorem character_swap {i j : Fin N} (hij : i ≠ j) :
    (perm (Equiv.swap i j)).character = (N : ℂ) - 2 := by
  have h : ∀ a, (if Equiv.swap i j a = a then (1 : ℂ) else 0) =
      1 - (if a = i then 1 else 0) - if a = j then 1 else 0 := by
    intro a
    rcases eq_or_ne a i with rfl | hi
    · simp [hij, hij.symm]
    · rcases eq_or_ne a j with rfl | hj
      · simp [hij, hi]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  simp only [character, perm, h, Finset.sum_sub_distrib]
  simp
  ring

theorem nonempty_spectralState_transposition (hN : 2 ≤ N) (hS : M.ContainsSym) :
    Nonempty (M.SpectralState (N - 2)) := by
  let τ := Equiv.swap (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩
  obtain ⟨φ, hφ⟩ := M.exists_point hS τ
  refine ⟨{ φ := φ, one := by simpa using hφ 1, nonneg := fun f => ?_, eigen := ?_ }⟩
  · obtain ⟨g, hg, hg'⟩ := M.exists_star f
    rw [hg, ← map_mul, hφ, map_mul, ← hg' τ]
    exact star_mul_self_nonneg _
  · let f : Poly N := ∑ a, FreeAlgebra.ι ℂ (a, a) - algebraMap ℂ _ (((N : ℝ) - 2 : ℝ) : ℂ)
    have hf : ∀ {B : Type _} [CStarAlgebra B] (M' : MagicUnitary N B),
        M'.eval f = M'.character - (((N : ℝ) - 2 : ℝ) : ℂ) • 1 := fun M' => by
      rw [map_sub, eval_character, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    obtain ⟨g, hg, -⟩ := M.exists_star f
    have hτ : (perm τ).eval f = 0 := by
      rw [map_sub, eval_character, character_swap (by simp [Fin.ext_iff]), AlgHom.commutes]
      simp
    rw [← hf M, hg, ← map_mul, hφ, map_mul, hτ, mul_zero]

end MagicUnitary

end MaxQSub.General
