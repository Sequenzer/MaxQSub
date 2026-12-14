import MaxQSub.Positivity
import MaxQSub.Model
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

namespace MaxQSub

open scoped TensorProduct ComplexOrder

def blk : Fin 6 → Fin 4 := ![0, 0, 1, 1, 2, 3]

theorem blk_three : ∀ c j k : Fin 6, blk c = blk j → blk c = blk k → c ≠ j → c ≠ k → j ≠ k →
    False := by decide

theorem relabel_relabel (σ τ σ' τ' : S6) (l : List (Fin 6 × Fin 6)) :
    MagicUnitary.relabel σ' τ' (MagicUnitary.relabel σ τ l) =
      MagicUnitary.relabel (σ' * σ) (τ' * τ) l := by
  simp [MagicUnitary.relabel, Function.comp_def]

theorem perm_mono_relabel (ρ σ τ : S6) (l : List (Fin 6 × Fin 6)) :
    (perm ρ).mono (MagicUnitary.relabel σ τ l) = (perm (σ⁻¹ * ρ * τ)).mono l := by
  simp only [MagicUnitary.mono, MagicUnitary.relabel, List.map_map]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  simp [perm, Equiv.symm_apply_eq]

theorem perm_mono_o2 (ρ : S6) {a b c j k : Fin 6} (hab : a ≠ b) :
    (perm ρ).mono [(a, c), (b, j), (a, k), (b, c)] = 0 := by
  simp only [MagicUnitary.mono, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  calc _ = (perm ρ).u b j * (perm ρ).u a k * ((perm ρ).u a c * (perm ρ).u b c) := by ring
    _ = 0 := by rw [(perm ρ).col_orth c hab, mul_zero]

namespace MagicUnitary

variable {A : Type} [CStarAlgebra A]

def pi {ι : Type} [Fintype ι] (F : ι → MagicUnitary A) : MagicUnitary (ι → A) where
  u i j x := (F x).u i j
  proj i j := ⟨funext fun x => (F x).idem i j, funext fun x => (F x).star_u i j⟩
  row i := funext fun x => by simpa [Finset.sum_apply] using (F x).row i
  col j := funext fun x => by simpa [Finset.sum_apply] using (F x).col j

def scalarPerm (ρ : S6) : MagicUnitary A where
  u i j := (perm ρ).u i j • 1
  proj i j := by
    by_cases h : ρ j = i
    · simp [perm, h, IsStarProjection.one]
    · simp [perm, h, IsStarProjection.zero]
  row i := by rw [← Finset.sum_smul, (perm ρ).row, one_smul]
  col j := by rw [← Finset.sum_smul, (perm ρ).col, one_smul]

theorem mono_pi {ι : Type} [Fintype ι] (F : ι → MagicUnitary A) (l : List (Fin 6 × Fin 6)) :
    (pi F).mono l = fun x => (F x).mono l := by
  funext x
  induction l with
  | nil => simp [mono]
  | cons y l ih =>
    simp only [mono, List.map_cons, List.prod_cons] at ih ⊢
    rw [Pi.mul_apply, ih]
    rfl

theorem eval_pi {ι : Type} [Fintype ι] (F : ι → MagicUnitary A) (f : Poly) (x : ι) :
    (pi F).eval f x = (F x).eval f := by
  have : (Pi.evalAlgHom ℂ (fun _ => A) x).comp (pi F).eval = (F x).eval :=
    FreeAlgebra.hom_ext (funext fun y => by simp [eval, pi])
  exact DFunLike.congr_fun this f

theorem mono_reindex (M : MagicUnitary A) (σ τ : S6) (l : List (Fin 6 × Fin 6)) :
    (M.reindex σ τ).mono l = M.mono (relabel σ τ l) := by
  simp [mono, reindex, relabel, Function.comp_def]

theorem eval_scalarPerm (ρ : S6) (f : Poly) :
    (scalarPerm (A := A) ρ).eval f = algebraMap ℂ A ((perm ρ).eval f) := by
  have : (Algebra.ofId ℂ A).comp (perm ρ).eval = (scalarPerm ρ).eval :=
    FreeAlgebra.hom_ext (funext fun x => by simp [eval, scalarPerm, Algebra.algebraMap_eq_smul_one])
  exact (DFunLike.congr_fun this f).symm

theorem mono_scalarPerm (ρ : S6) (l : List (Fin 6 × Fin 6)) :
    (scalarPerm (A := A) ρ).mono l = algebraMap ℂ A ((perm ρ).mono l) := by
  rw [← eval_monoPoly, eval_scalarPerm, eval_monoPoly]

variable (p q r : A) (hp : IsStarProjection p) (hq : IsStarProjection q)
  (hr : IsStarProjection r)

def block : MagicUnitary A where
  u := ![![p, 1 - p, 0, 0, 0, 0], ![1 - p, p, 0, 0, 0, 0], ![0, 0, q, 1 - q, 0, 0],
    ![0, 0, 1 - q, q, 0, 0], ![0, 0, 0, 0, r, 1 - r], ![0, 0, 0, 0, 1 - r, r]]
  proj i j := by
    fin_cases i <;> fin_cases j <;>
      simp [hp, hq, hr, hp.one_sub, hq.one_sub, hr.one_sub, IsStarProjection.zero]
  row i := by fin_cases i <;> simp [Fin.sum_univ_succ]
  col j := by fin_cases j <;> simp [Fin.sum_univ_succ]

def blk3 : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

theorem eq_block_of_offBlock (N : MagicUnitary A) (h : ∀ i j, blk3 i ≠ blk3 j → N.u i j = 0) :
    N.u = (block (N.u 0 0) (N.u 2 2) (N.u 4 4) (N.proj 0 0) (N.proj 2 2) (N.proj 4 4)).u := by
  have hr := N.row
  have hc := N.col
  simp only [Fin.sum_univ_six] at hr hc
  have r0 := hr 0; have r1 := hr 1; have r2 := hr 2; have r3 := hr 3; have r4 := hr 4
  have r5 := hr 5; have c0 := hc 0; have c2 := hc 2; have c4 := hc 4
  simp (disch := decide) only [h, zero_add, add_zero] at r0 r1 r2 r3 r4 r5 c0 c2 c4
  have e01 := eq_sub_of_add_eq' r0; have e10 := eq_sub_of_add_eq' c0
  have e23 := eq_sub_of_add_eq' r2; have e32 := eq_sub_of_add_eq' c2
  have e45 := eq_sub_of_add_eq' r4; have e54 := eq_sub_of_add_eq' c4
  have e11 : N.u 1 1 = N.u 0 0 := by rw [eq_sub_of_add_eq' r1, e10, sub_sub_cancel]
  have e33 : N.u 3 3 = N.u 2 2 := by rw [eq_sub_of_add_eq' r3, e32, sub_sub_cancel]
  have e55 : N.u 5 5 = N.u 4 4 := by rw [eq_sub_of_add_eq' r5, e54, sub_sub_cancel]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [block, e01, e10, e11, e23, e32, e33, e45, e54, e55] <;>
    exact h _ _ (by decide)

theorem block_u_eq_zero {i j : Fin 6} (h : blk i ≠ blk j) :
    (block p q 1 hp hq (IsStarProjection.one A)).u i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [blk, block] at h ⊢

theorem block_mono_o2 {a b c j k : Fin 6} (hcj : c ≠ j) (hck : c ≠ k) (hjk : j ≠ k) :
    (block p q 1 hp hq (IsStarProjection.one A)).mono [(a, c), (b, j), (a, k), (b, c)] = 0 := by
  simp only [mono, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  by_cases h1 : blk a = blk c
  swap
  · rw [block_u_eq_zero p q hp hq h1, zero_mul]
  by_cases h2 : blk b = blk j
  swap
  · rw [block_u_eq_zero p q hp hq h2, zero_mul, mul_zero]
  by_cases h3 : blk a = blk k
  swap
  · rw [block_u_eq_zero p q hp hq h3, zero_mul, mul_zero, mul_zero]
  by_cases h4 : blk b = blk c
  swap
  · rw [block_u_eq_zero p q hp hq h4, mul_zero, mul_zero, mul_zero]
  exact (blk_three c j k (h4.symm.trans h2) (h1.symm.trans h3) hcj hck hjk).elim

theorem block_mono_eq_zero {l : List (Fin 6 × Fin 6)} (h : ∃ y ∈ l, blk y.1 ≠ blk y.2) :
    (block p q 1 hp hq (IsStarProjection.one A)).mono l = 0 := by
  obtain ⟨y, hy, hne⟩ := h
  exact List.prod_eq_zero (List.mem_map.2 ⟨y, hy, block_u_eq_zero p q hp hq hne⟩)

abbrev Idx := S6 × S6 ⊕ S6

def blockModel : MagicUnitary (Idx → A) :=
  pi (Sum.elim (fun g => (block p q 1 hp hq (IsStarProjection.one A)).reindex g.1 g.2)
    scalarPerm)

theorem blockModel_symmetric : (blockModel p q hp hq).Symmetric := by
  intro l hl σ τ
  rw [blockModel, mono_pi] at hl ⊢
  funext x
  rcases x with ⟨σ', τ'⟩ | ρ
  · have h := congrFun hl (Sum.inl (σ' * σ, τ' * τ))
    simp only [Sum.elim_inl, mono_reindex, Pi.zero_apply] at h ⊢
    rwa [relabel_relabel]
  · have h := congrFun hl (Sum.inr (σ⁻¹ * ρ * τ))
    simp only [Sum.elim_inr, mono_scalarPerm, Pi.zero_apply] at h ⊢
    rwa [perm_mono_relabel]

theorem blockModel_containsSym [Nontrivial A] : (blockModel p q hp hq).ContainsSym := by
  intro f hf ρ
  have h := congrFun hf (Sum.inr ρ)
  rw [blockModel, eval_pi, Pi.zero_apply] at h
  simp only [Sum.elim_inr, eval_scalarPerm] at h
  exact (algebraMap ℂ A).injective (h.trans (map_zero _).symm)

theorem blockModel_mono_o2 {a b c j k : Fin 6} (hab : a ≠ b) (hcj : c ≠ j) (hck : c ≠ k)
    (hjk : j ≠ k) : (blockModel p q hp hq).mono [(a, c), (b, j), (a, k), (b, c)] = 0 := by
  rw [blockModel, mono_pi]
  funext x
  rcases x with ⟨σ, τ⟩ | ρ
  · simp only [Sum.elim_inl, mono_reindex, relabel, List.map_cons, List.map_nil, Pi.zero_apply]
    exact block_mono_o2 p q hp hq (τ.injective.ne hcj) (τ.injective.ne hck) (τ.injective.ne hjk)
  · simp only [Sum.elim_inr, mono_scalarPerm, perm_mono_o2 ρ hab, map_zero, Pi.zero_apply]

theorem mul_map_coproduct_mono4 (N : MagicUnitary A) (y₁ y₂ y₃ y₄ : Fin 6 × Fin 6) :
    LinearMap.mul' ℂ A (Algebra.TensorProduct.map N.eval N.eval
      (coproduct (monoPoly [y₁, y₂, y₃, y₄]))) =
      ∑ k₄, ∑ k₃, ∑ k₂, ∑ k₁, N.mono [(y₁.1, k₁), (y₂.1, k₂), (y₃.1, k₃), (y₄.1, k₄),
        (k₁, y₁.2), (k₂, y₂.2), (k₃, y₃.2), (k₄, y₄.2)] := by
  simp [monoPoly, coproduct, eval, mono, Finset.mul_sum, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]

end MagicUnitary

open MagicUnitary

theorem commute_of_block_stab {B : Type} [CStarAlgebra B] (M : MagicUnitary B)
    (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (hStab : ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'),
      (∀ f, M.eval f = 0 → N.eval f = 0) → N.u 5 5 = 1 → N.IsClassical)
    {B' : Type} [CStarAlgebra B'] {p q r : B'} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hr : IsStarProjection r)
    (hker : ∀ f, M.eval f = 0 → (block p q r hp hq hr).eval f = 0) (hr01 : r = 1 ∨ r = 0) :
    Commute p q := by
  rcases hr01 with rfl | rfl
  · exact hStab B' _ hker (by simp [block]) 0 0 2 2
  · have hN := hStab B' ((block p q 0 hp hq hr).reindex (Equiv.swap 4 5) 1)
      (fun f hf => by
        rw [← eval_act_eq_reindex]
        exact hker _ (M.eval_act hΔ hS _ _ hf))
      (by simp [block, reindex])
    simpa [block, reindex, Equiv.swap_apply_of_ne_of_ne] using hN 0 0 2 2

theorem sum4_eq_single {M : Type*} [AddCommMonoid M] (g : Fin 6 → Fin 6 → Fin 6 → Fin 6 → M)
    (a b c d : Fin 6) (h : ∀ i j k l, (i, j, k, l) ≠ (a, b, c, d) → g i j k l = 0) :
    ∑ i, ∑ j, ∑ k, ∑ l, g i j k l = g a b c d := by
  have hprod : ∑ i, ∑ j, ∑ k, ∑ l, g i j k l =
      ∑ x : Fin 6 × Fin 6 × Fin 6 × Fin 6, g x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    simp only [Fintype.sum_prod_type]
  rw [hprod, Fintype.sum_eq_single (a, b, c, d) fun x hx => h _ _ _ _ hx]

abbrev M2 := CStarMatrix (Fin 2) (Fin 2) ℂ

noncomputable def p0 : M2 := CStarMatrix.ofMatrix !![1, 0; 0, 0]

noncomputable def q0 : M2 := CStarMatrix.ofMatrix !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

theorem p0_proj : IsStarProjection p0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [p0, CStarMatrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [p0, CStarMatrix.star_apply]

theorem q0_proj : IsStarProjection q0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [q0, CStarMatrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [q0, CStarMatrix.star_apply]

theorem blockModel_not_classical : ¬ (blockModel p0 q0 p0_proj q0_proj).IsClassical := by
  intro h
  have hpq := congrFun (h 0 0 2 2).eq (Sum.inl (1, 1))
  have h01 := congrArg (fun m : M2 => m 0 1) hpq
  norm_num [blockModel, pi, reindex, block, p0, q0, CStarMatrix.mul_apply, Fin.sum_univ_two]
    at h01

theorem blockModel_not_hasCoproduct : ¬ (blockModel p0 q0 p0_proj q0_proj).HasCoproduct := by
  intro hΔ
  have hf : (blockModel p0 q0 p0_proj q0_proj).eval (monoPoly [(0, 0), (1, 1), (0, 2), (1, 0)]) = 0 := by
    rw [eval_monoPoly]
    exact blockModel_mono_o2 p0 q0 p0_proj q0_proj (by decide) (by decide) (by decide) (by decide)
  have h := mul_map_coproduct_mono4 (blockModel p0 q0 p0_proj q0_proj) (0, 0) (1, 1) (0, 2) (1, 0)
  rw [hΔ _ hf, map_zero] at h
  have hs := congrFun h (Sum.inl (Equiv.swap 1 2, 1))
  simp only [Pi.zero_apply, Finset.sum_apply, blockModel, mono_pi, Sum.elim_inl,
    mono_reindex] at hs
  have hsupp : ∀ l k j i : Fin 6, (l, k, j, i) ≠ (2, 1, 2, 0) →
      ∃ y ∈ relabel (Equiv.swap 1 2) 1 [(0, i), (1, j), (0, k), (1, l), (i, 0), (j, 1), (k, 2),
        (l, 0)], blk y.1 ≠ blk y.2 := by
    decide
  rw [sum4_eq_single _ 2 1 2 0 fun l k j i hne =>
    block_mono_eq_zero p0 q0 p0_proj q0_proj (hsupp l k j i hne)] at hs
  have h01 := congrArg (fun m : M2 => m 0 1) hs
  norm_num [relabel, mono, block, p0, q0, CStarMatrix.mul_apply, CStarMatrix.one_apply,
    Fin.sum_univ_two, Equiv.swap_apply_def] at h01

theorem o2_not_symmetric_consequence :
    ¬ ∀ (B : Type) [CStarAlgebra B] (M : MagicUnitary B), M.Symmetric → M.ContainsSym →
      (∀ a b c j k : Fin 6, a ≠ b → c ≠ j → c ≠ k → j ≠ k →
        M.mono [(a, c), (b, j), (a, k), (b, c)] = 0) → M.IsClassical :=
  fun h => blockModel_not_classical (h _ _ (blockModel_symmetric p0 q0 p0_proj q0_proj)
    (blockModel_containsSym p0 q0 p0_proj q0_proj)
    fun _ _ _ _ _ hab hcj hck hjk => blockModel_mono_o2 p0 q0 p0_proj q0_proj hab hcj hck hjk)

end MaxQSub
