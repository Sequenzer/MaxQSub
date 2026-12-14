import MaxQSub.Obstruction
import MaxQSub.Groebner
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

namespace MaxQSub

open scoped TensorProduct

def monoPoly (l : List (Fin 6 × Fin 6)) : Poly := (l.map fun x => U x.1 x.2).prod

theorem act_monoPoly (σ τ : Equiv.Perm (Fin 6)) (l : List (Fin 6 × Fin 6)) :
    act σ τ (monoPoly l) = monoPoly (MagicUnitary.relabel σ τ l) := by
  simp [monoPoly, MagicUnitary.relabel, map_list_prod, Function.comp_def]

theorem act_eq_comp (σ τ : Equiv.Perm (Fin 6)) : act σ τ = (act σ 1).comp (act 1 τ) :=
  FreeAlgebra.hom_ext (funext fun x => by simp [act])

def Compatible (x y : Fin 6 × Fin 6) : Prop := x.1 = y.1 ↔ x.2 = y.2

theorem Compatible.refl (x : Fin 6 × Fin 6) : Compatible x x := iff_of_true rfl rfl

theorem Compatible.symm {x y : Fin 6 × Fin 6} (h : Compatible x y) : Compatible y x := by
  unfold Compatible at *
  rw [eq_comm, h]
  exact eq_comm

theorem exists_perm_of_compatible (l : List (Fin 6 × Fin 6))
    (h : ∀ x ∈ l, ∀ y ∈ l, Compatible x y) : ∃ σ : Equiv.Perm (Fin 6), ∀ x ∈ l, σ x.2 = x.1 := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons x l ih =>
    obtain ⟨σ, hσ⟩ := ih fun a ha b hb => h a (by simp [ha]) b (by simp [hb])
    refine ⟨Equiv.swap (σ x.2) x.1 * σ, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · simp
    have hc := h x (by simp) y (by simp [hy])
    show Equiv.swap (σ x.2) x.1 (σ y.2) = y.1
    by_cases hxy : x.1 = y.1
    · rw [hc.1 hxy, hσ y hy, Equiv.swap_apply_left, hxy]
    · rw [hσ y hy]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => hxy (hc.2 ?_)) (Ne.symm hxy)
      exact (σ.injective ((hσ y hy).trans e)).symm

theorem perm_mono_eq_one {σ : Equiv.Perm (Fin 6)} {l : List (Fin 6 × Fin 6)}
    (h : ∀ x ∈ l, σ x.2 = x.1) : (perm σ).mono l = 1 :=
  List.prod_eq_one fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simp [perm, h x hx]

namespace MagicUnitary

theorem clash_mul_eq_zero {A : Type*} [CStarAlgebra A] (N : MagicUnitary A)
    {x y : Fin 6 × Fin 6} (h : ¬ Compatible x y) : N.u x.1 x.2 * N.u y.1 y.2 = 0 := by
  obtain ⟨a, c⟩ := x
  obtain ⟨b, j⟩ := y
  simp only [Compatible] at h ⊢
  by_cases hab : a = b
  · subst hab
    exact N.row_orth a fun e => h (iff_of_true rfl e)
  · obtain rfl : c = j := by_contra fun hcj => h (iff_of_false hab hcj)
    exact N.col_orth c hab

variable {B : Type} [CStarAlgebra B] (M : MagicUnitary B)

theorem eval_monoPoly (l : List (Fin 6 × Fin 6)) : M.eval (monoPoly l) = M.mono l := by
  simp [monoPoly, mono, eval, map_list_prod, Function.comp_def]

theorem exists_factor {C : Type*} [AddCommGroup C] [Module ℂ C] {φ : Poly →ₗ[ℂ] C}
    (hφ : ∀ f, M.eval f = 0 → φ f = 0) : ∃ ψ : B →ₗ[ℂ] C, ∀ f, ψ (M.eval f) = φ f := by
  have hker : LinearMap.ker M.eval.toLinearMap ≤ LinearMap.ker φ :=
    fun f hf => LinearMap.mem_ker.2 (hφ f (by simpa using hf))
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ((LinearMap.ker M.eval.toLinearMap).liftQ φ hker ∘ₗ
    M.eval.toLinearMap.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ψ, fun f => ?_⟩
  have h := LinearMap.congr_fun hψ
    ⟨M.eval.toLinearMap f, LinearMap.mem_range_self M.eval.toLinearMap f⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h
  rwa [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h

theorem coproduct_slice (hΔ : M.HasCoproduct) {C D : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup D] [Module ℂ D] {φ : Poly →ₗ[ℂ] C} {ψ : Poly →ₗ[ℂ] D}
    (hφ : ∀ f, M.eval f = 0 → φ f = 0) (hψ : ∀ f, M.eval f = 0 → ψ f = 0)
    {f : Poly} (hf : M.eval f = 0) : TensorProduct.map φ ψ (coproduct f) = 0 := by
  obtain ⟨φ', hφ'⟩ := M.exists_factor hφ
  obtain ⟨ψ', hψ'⟩ := M.exists_factor hψ
  have hfactor : TensorProduct.map φ ψ =
      TensorProduct.map φ' ψ' ∘ₗ (Algebra.TensorProduct.map M.eval M.eval).toLinearMap :=
    TensorProduct.ext' fun x y => by simp [hφ', hψ']
  rw [hfactor, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hΔ f hf, map_zero]

theorem pinned_slice_eq_zero (hΔ : M.HasCoproduct) {f : Poly} (hf : M.eval f = 0) (x : B) :
    LinearMap.mul' ℂ B (TensorProduct.map LinearMap.id (LinearMap.mulLeft ℂ x)
      (Algebra.TensorProduct.map M.eval M.eval (coproduct f))) = 0 := by
  rw [hΔ f hf, map_zero, map_zero]

theorem eval_act_left (hΔ : M.HasCoproduct) (hS : M.ContainsSym) (σ : Equiv.Perm (Fin 6))
    {f : Poly} (hf : M.eval f = 0) : M.eval (act σ 1 f) = 0 := by
  have hslice : (Algebra.TensorProduct.lid ℂ B).toAlgHom.comp
      ((Algebra.TensorProduct.map (perm σ⁻¹).eval M.eval).comp coproduct) =
      M.eval.comp (act σ 1) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [coproduct, eval, perm, act, Equiv.symm_apply_eq, ite_smul]
  calc M.eval (act σ 1 f) = Algebra.TensorProduct.lid ℂ B (TensorProduct.map
        (perm σ⁻¹).eval.toLinearMap M.eval.toLinearMap (coproduct f)) :=
        (DFunLike.congr_fun hslice f).symm
    _ = 0 := by
      rw [M.coproduct_slice hΔ (fun g hg => hS g hg σ⁻¹) (fun g hg => by simpa using hg) hf,
        map_zero]

theorem eval_act_right (hΔ : M.HasCoproduct) (hS : M.ContainsSym) (τ : Equiv.Perm (Fin 6))
    {f : Poly} (hf : M.eval f = 0) : M.eval (act 1 τ f) = 0 := by
  have hslice : (Algebra.TensorProduct.rid ℂ ℂ B).toAlgHom.comp
      ((Algebra.TensorProduct.map M.eval (perm τ).eval).comp coproduct) =
      M.eval.comp (act 1 τ) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [coproduct, eval, perm, act, ite_smul]
  calc M.eval (act 1 τ f) = Algebra.TensorProduct.rid ℂ ℂ B (TensorProduct.map
        M.eval.toLinearMap (perm τ).eval.toLinearMap (coproduct f)) :=
        (DFunLike.congr_fun hslice f).symm
    _ = 0 := by
      rw [M.coproduct_slice hΔ (fun g hg => by simpa using hg) (fun g hg => hS g hg τ) hf,
        map_zero]

theorem eval_act (hΔ : M.HasCoproduct) (hS : M.ContainsSym) (σ τ : Equiv.Perm (Fin 6))
    {f : Poly} (hf : M.eval f = 0) : M.eval (act σ τ f) = 0 := by
  rw [act_eq_comp, AlgHom.comp_apply]
  exact M.eval_act_left hΔ hS σ (M.eval_act_right hΔ hS τ hf)

theorem symmetric_of_intermediate (hΔ : M.HasCoproduct) (hS : M.ContainsSym) : M.Symmetric := by
  intro l hl σ τ
  rw [← eval_monoPoly, ← act_monoPoly]
  exact M.eval_act hΔ hS σ τ (by rwa [eval_monoPoly])

theorem isClassical_of_commute (hM : M.Symmetric) {a b c j : Fin 6} (hab : a ≠ b) (hcj : c ≠ j)
    (h : M.u a c * M.u b j = M.u b j * M.u a c) : M.IsClassical := by
  intro i k i' k'
  by_cases hii : i = i'
  · subst hii
    by_cases hkk : k = k'
    · subst hkk
      exact Commute.refl _
    · exact (M.row_orth i hkk).trans (M.row_orth i (Ne.symm hkk)).symm
  by_cases hkk : k = k'
  · subst hkk
    exact (M.col_orth k hii).trans (M.col_orth k (Ne.symm hii)).symm
  obtain ⟨σ, hσ⟩ := exists_perm_extend (injective2 hab) (injective2 hii)
  obtain ⟨τ, hτ⟩ := exists_perm_extend (injective2 hcj) (injective2 hkk)
  have hσ0 := hσ 0
  have hσ1 := hσ 1
  have hτ0 := hτ 0
  have hτ1 := hτ 1
  simp only [Matrix.cons_val] at hσ0 hσ1 hτ0 hτ1
  refine (M.commute_iff_mono).2 fun l hl => ?_
  have hlc : τ⁻¹ l ≠ c := fun e => hl (by rw [← hτ0, ← e]; simp)
  simpa [relabel, hσ0, hσ1, hτ0, hτ1] using hM _ ((M.commute_iff_mono).1 h (τ⁻¹ l) hlc) σ τ

theorem mono_three_dichotomy (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (x y z : Fin 6 × Fin 6) (hm : M.mono [x, y, z] = 0) :
    M.IsClassical ∨ ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), N.mono [x, y, z] = 0 := by
  have hM := M.symmetric_of_intermediate hΔ hS
  have hmono : ∀ {B' : Type} [CStarAlgebra B'] (N : MagicUnitary B'),
      N.mono [x, y, z] = N.u x.1 x.2 * (N.u y.1 y.2 * N.u z.1 z.2) := fun N => by
    simp [mono]
  by_cases hxy : Compatible x y
  swap
  · exact Or.inr fun B' _ N => by rw [hmono, ← mul_assoc, N.clash_mul_eq_zero hxy, zero_mul]
  by_cases hyz : Compatible y z
  swap
  · exact Or.inr fun B' _ N => by rw [hmono, N.clash_mul_eq_zero hyz, mul_zero]
  left
  by_cases hxz : Compatible x z
  · obtain ⟨σ, hσ⟩ := exists_perm_of_compatible [x, y, z] fun p hp q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact Compatible.refl _ | assumption | exact hxy.symm | exact hyz.symm | exact hxz.symm
    have h := hS _ (by rwa [eval_monoPoly]) σ
    rw [eval_monoPoly, perm_mono_eq_one hσ] at h
    exact absurd h one_ne_zero
  obtain ⟨a, c⟩ := x
  obtain ⟨b, j⟩ := y
  obtain ⟨e, k⟩ := z
  simp only [Compatible] at hxy hyz hxz
  have hab : a ≠ b := fun h => hxz (by subst h; obtain rfl := hxy.1 rfl; exact hyz)
  have hcj : c ≠ j := fun h => hab (hxy.2 h)
  have hbe : b ≠ e := fun h => hxz (by subst h; obtain rfl := hyz.1 rfl; exact hxy)
  have hjk : j ≠ k := fun h => hbe (hyz.2 h)
  by_cases hae : a = e
  · subst hae
    have hck : c ≠ k := fun h => hxz (iff_of_true rfl h)
    have h := M.transpose.deg3_commute (M.symmetric_transpose hM) hck hjk hab
      (by rw [mono_transpose]; simpa using hm)
    exact M.isClassical_of_commute hM hab hcj h
  · obtain rfl : c = k := by_contra fun h => hxz (iff_of_false hae h)
    exact M.isClassical_of_commute hM hab hcj (M.deg3_commute hM hae hbe hcj hm)

theorem exists_commute_of_not_full (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (hF : ¬ M.IsFull) : ∃ a b c j, a ≠ b ∧ c ≠ j ∧ M.u a c * M.u b j = M.u b j * M.u a c := by
  sorry

end MagicUnitary

theorem maximal_of_bridge (B : Type) [CStarAlgebra B] (M : MagicUnitary B)
    (hΔ : M.HasCoproduct) (hS : M.ContainsSym) : M.IsClassical ∨ M.IsFull := by
  by_cases hF : M.IsFull
  · exact Or.inr hF
  obtain ⟨a, b, c, j, hab, hcj, h⟩ := M.exists_commute_of_not_full hΔ hS hF
  exact Or.inl (M.isClassical_of_commute (M.symmetric_of_intermediate hΔ hS) hab hcj h)

end MaxQSub
