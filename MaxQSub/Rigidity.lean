import MaxQSub.Bridge

namespace MaxQSub

open scoped TensorProduct

abbrev Fn := Poly →ₗ[ℂ] ℂ

noncomputable def pair (φ ψ : Fn) : Poly ⊗[ℂ] Poly →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φ ψ

noncomputable def conv (φ ψ : Fn) : Fn := pair φ ψ ∘ₗ coproduct.toLinearMap

noncomputable def chi (σ : Equiv.Perm (Fin 6)) : Fn := (perm σ).eval.toLinearMap

def IsDerivation (α β δ : Fn) : Prop := ∀ f g, δ (f * g) = α f * δ g + δ f * β g

def Kills {B : Type} [CStarAlgebra B] (M : MagicUnitary B) (φ : Fn) : Prop :=
  ∀ f, M.eval f = 0 → φ f = 0

@[simp] theorem pair_tmul (φ ψ : Fn) (a b : Poly) : pair φ ψ (a ⊗ₜ b) = φ a * ψ b := rfl

theorem conv_apply (φ ψ : Fn) (f : Poly) : conv φ ψ f = pair φ ψ (coproduct f) := rfl

theorem coproduct_U (i j : Fin 6) : coproduct (U i j) = ∑ k, U i k ⊗ₜ U k j :=
  FreeAlgebra.lift_ι_apply _ _

theorem conv_U (φ ψ : Fn) (i j : Fin 6) : conv φ ψ (U i j) = ∑ k, φ (U i k) * ψ (U k j) := by
  simp [conv_apply, coproduct_U, map_sum]

@[simp] theorem chi_U (σ : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    chi σ (U i j) = if σ j = i then 1 else 0 := by
  simp [chi, MagicUnitary.eval, perm]

theorem chi_mul (σ : Equiv.Perm (Fin 6)) (f g : Poly) : chi σ (f * g) = chi σ f * chi σ g :=
  map_mul (perm σ).eval f g

theorem chi_one (σ : Equiv.Perm (Fin 6)) : chi σ 1 = 1 := map_one (perm σ).eval

theorem isDerivation_chi (σ : Equiv.Perm (Fin 6)) : IsDerivation (chi σ) 0 (chi σ) := by
  intro f g; simp [chi_mul]

theorem pair_mul {α β γ δ x y : Fn} (hx : IsDerivation α β x) (hy : IsDerivation γ δ y)
    (F G : Poly ⊗[ℂ] Poly) :
    pair x y (F * G) = pair α γ F * pair x y G + pair x y F * pair β δ G
      + pair x γ F * pair β y G + pair α y F * pair x δ G := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [add_mul, map_add]; linear_combination h₁ + h₂
  | tmul a b =>
    induction G using TensorProduct.inductionOn with
    | add G₁ G₂ h₁ h₂ => simp only [mul_add, map_add]; linear_combination h₁ + h₂
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, hx a c, hy b d]
      ring

theorem conv_mul {α β γ δ x y : Fn} (hx : IsDerivation α β x) (hy : IsDerivation γ δ y)
    (f g : Poly) :
    conv x y (f * g) = conv α γ f * conv x y g + conv x y f * conv β δ g
      + conv x γ f * conv β y g + conv α y f * conv x δ g := by
  simp only [conv_apply, map_mul]
  exact pair_mul hx hy _ _

theorem conv_zero_left (ψ : Fn) : conv 0 ψ = 0 := by
  ext f; simp [conv_apply, pair]

theorem conv_zero_right (φ : Fn) : conv φ 0 = 0 := by
  ext f; simp [conv_apply, pair]

theorem IsDerivation.map_one {α β δ : Fn} (hα : α 1 = 1) (hβ : β 1 = 1)
    (hδ : IsDerivation α β δ) : δ 1 = 0 := by
  have := hδ 1 1; simp only [mul_one, hα, hβ, one_mul] at this; linear_combination -this

theorem eq_of_isDerivation {α β x y : Fn} (hα : α 1 = 1) (hβ : β 1 = 1)
    (hx : IsDerivation α β x) (hy : IsDerivation α β y) (h : ∀ i j, x (U i j) = y (U i j)) :
    x = y := by
  ext f
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, hx.map_one hα hβ, hy.map_one hα hβ]
  | grade1 v => exact h v.1 v.2
  | mul a b ha hb => rw [hx, hy, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem eq_of_mul {x y : Fn} (hx : ∀ f g, x (f * g) = x f * x g)
    (hy : ∀ f g, y (f * g) = y f * y g) (h1 : x 1 = y 1) (h : ∀ i j, x (U i j) = y (U i j)) :
    x = y := by
  ext f
  induction f using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, h1]
  | grade1 v => exact h v.1 v.2
  | mul a b ha hb => rw [hx, hy, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem conv_chi (σ τ : Equiv.Perm (Fin 6)) : conv (chi σ) (chi τ) = chi (σ * τ) := by
  refine eq_of_mul (fun f g => ?_) (chi_mul _) ?_ fun i j => ?_
  · have := conv_mul (isDerivation_chi σ) (isDerivation_chi τ) f g
    simpa [conv_zero_left, conv_zero_right] using this
  · rw [conv_apply, map_one, Algebra.TensorProduct.one_def, pair_tmul, chi_one, chi_one,
      chi_one, mul_one]
  · simp [conv_U, Equiv.Perm.mul_apply, eq_comm]


theorem pair_one_left (φ : Fn) (T : Poly ⊗[ℂ] Poly) :
    pair (chi 1) φ T = φ (Algebra.TensorProduct.lid ℂ Poly
      (Algebra.TensorProduct.map (perm 1).eval (AlgHom.id ℂ Poly) T)) := by
  induction T using TensorProduct.inductionOn with
  | tmul a b => simp [chi]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem pair_one_right (φ : Fn) (T : Poly ⊗[ℂ] Poly) :
    pair φ (chi 1) T = φ (Algebra.TensorProduct.rid ℂ ℂ Poly
      (Algebra.TensorProduct.map (AlgHom.id ℂ Poly) (perm 1).eval T)) := by
  induction T using TensorProduct.inductionOn with
  | tmul a b => simp [chi, mul_comm]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, h₁, h₂]

theorem counit_left : ((Algebra.TensorProduct.lid ℂ Poly).toAlgHom.comp
    ((Algebra.TensorProduct.map (perm 1).eval (AlgHom.id ℂ Poly)).comp coproduct)) =
    AlgHom.id ℂ Poly := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  obtain ⟨i, j⟩ := x
  simp [coproduct, MagicUnitary.eval, perm]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem counit_right : ((Algebra.TensorProduct.rid ℂ ℂ Poly).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℂ Poly) (perm 1).eval).comp coproduct)) =
    AlgHom.id ℂ Poly := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  obtain ⟨i, j⟩ := x
  simp [coproduct, MagicUnitary.eval, perm]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

@[simp] theorem conv_one_left (φ : Fn) : conv (chi 1) φ = φ := by
  ext f
  rw [conv_apply, pair_one_left]
  exact congrArg φ (AlgHom.congr_fun counit_left f)

@[simp] theorem conv_one_right (φ : Fn) : conv φ (chi 1) = φ := by
  ext f
  rw [conv_apply, pair_one_right]
  exact congrArg φ (AlgHom.congr_fun counit_right f)

theorem isDerivation_chi_conv {r q : Equiv.Perm (Fin 6)} {y : Fn}
    (hy : IsDerivation (chi r) (chi q) y) (p : Equiv.Perm (Fin 6)) :
    IsDerivation (chi (p * r)) (chi (p * q)) (conv (chi p) y) := by
  intro f g
  rw [conv_mul (isDerivation_chi p) hy, conv_chi, conv_chi]
  simp [conv_zero_left]

theorem isDerivation_conv_chi {r q : Equiv.Perm (Fin 6)} {y : Fn}
    (hy : IsDerivation (chi r) (chi q) y) (p : Equiv.Perm (Fin 6)) :
    IsDerivation (chi (r * p)) (chi (q * p)) (conv y (chi p)) := by
  intro f g
  rw [conv_mul hy (isDerivation_chi p), conv_chi, conv_chi]
  simp [conv_zero_right]

theorem IsDerivation.add {α β x y : Fn} (hx : IsDerivation α β x) (hy : IsDerivation α β y) :
    IsDerivation α β (x + y) := by
  intro f g; simp only [LinearMap.add_apply, hx f g, hy f g]; ring

theorem kills_conv {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    {φ ψ : Fn} (hφ : Kills M φ) (hψ : Kills M ψ) : Kills M (conv φ ψ) := fun f hf => by
  rw [conv_apply, pair, LinearMap.comp_apply, M.coproduct_slice hΔ hφ hψ hf, map_zero]

theorem kills_chi {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hS : M.ContainsSym)
    (σ : Equiv.Perm (Fin 6)) : Kills M (chi σ) := fun f hf => hS f hf σ

noncomputable def triMap (g : Equiv.Perm (Fin 6)) (X : Fin 6 → Fin 6 → ℂ) :
    Poly →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  FreeAlgebra.lift ℂ fun x => !![chi 1 (U x.1 x.2), X x.1 x.2; 0, chi g (U x.1 x.2)]

theorem triMap_entries (g : Equiv.Perm (Fin 6)) (X : Fin 6 → Fin 6 → ℂ) (f : Poly) :
    triMap g X f 0 0 = chi 1 f ∧ triMap g X f 1 0 = 0 ∧ triMap g X f 1 1 = chi g f := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
    simp [Algebra.algebraMap_eq_smul_one, chi_one]
  | grade1 v => obtain ⟨i, j⟩ := v; simp [triMap, eq_comm]
  | mul a b ha hb =>
    simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1,
      hb.2.2, chi_mul]
    simp
  | add a b ha hb => simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

noncomputable def derivOf (g : Equiv.Perm (Fin 6)) (X : Fin 6 → Fin 6 → ℂ) : Fn where
  toFun f := triMap g X f 0 1
  map_add' a b := by simp
  map_smul' c a := by simp

theorem derivOf_U (g : Equiv.Perm (Fin 6)) (X : Fin 6 → Fin 6 → ℂ) (i j : Fin 6) :
    derivOf g X (U i j) = X i j := by
  simp [derivOf, triMap]

theorem isDerivation_derivOf (g : Equiv.Perm (Fin 6)) (X : Fin 6 → Fin 6 → ℂ) :
    IsDerivation (chi 1) (chi g) (derivOf g X) := by
  intro f f'
  have h := triMap_entries g X f
  have h' := triMap_entries g X f'
  simp only [derivOf, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Matrix.mul_apply,
    Fin.sum_univ_two, h.1, h'.2.2]

theorem cyclic_bracket {p₁ p₂ p₃ p₄ h : Equiv.Perm (Fin 6)} {x₁ x₂ x₃ x₄ : Fn}
    (h₁₂ : p₁ * p₂ = h) (h₂₃ : p₂ * p₃ = h) (h₃₄ : p₃ * p₄ = h) (h₄₁ : p₄ * p₁ = h)
    (hx₁ : IsDerivation (chi 1) (chi p₁) x₁) (hx₂ : IsDerivation (chi 1) (chi p₂) x₂)
    (hx₃ : IsDerivation (chi 1) (chi p₃) x₃) (hx₄ : IsDerivation (chi 1) (chi p₄) x₄)
    (hc₁ : conv (chi p₁) x₂ + conv x₄ (chi p₁) = 0) (hc₂ : conv (chi p₂) x₃ + conv x₁ (chi p₂) = 0)
    (hc₃ : conv (chi p₃) x₄ + conv x₂ (chi p₃) = 0) (hc₄ : conv (chi p₄) x₁ + conv x₃ (chi p₄) = 0) :
    IsDerivation (chi 1) (chi h) (conv x₁ x₂ + conv x₂ x₃ + conv x₃ x₄ + conv x₄ x₁) := by
  intro f g
  have e₁ := LinearMap.congr_fun hc₁ g
  have e₂ := LinearMap.congr_fun hc₂ g
  have e₃ := LinearMap.congr_fun hc₃ g
  have e₄ := LinearMap.congr_fun hc₄ g
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at e₁ e₂ e₃ e₄ ⊢
  rw [conv_mul hx₁ hx₂, conv_mul hx₂ hx₃, conv_mul hx₃ hx₄, conv_mul hx₄ hx₁]
  simp only [conv_chi, conv_one_left, conv_one_right, h₁₂, h₂₃, h₃₄, h₄₁]
  linear_combination x₁ f * e₁ + x₂ f * e₂ + x₃ f * e₃ + x₄ f * e₄


def mkPerm (f g : Fin 6 → Fin 6) (h : ∀ x, g (f x) = x) (h' : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 6) := ⟨f, g, h, h'⟩

def dmat (p : Equiv.Perm (Fin 6)) (α : Fin 6 → ℤ) (i j : Fin 6) : ℤ :=
  α i * ((if i = j then 1 else 0) - (if p j = i then 1 else 0))

noncomputable def xd (p : Equiv.Perm (Fin 6)) (α : Fin 6 → ℤ) : Fn :=
  derivOf p fun i j => (dmat p α i j : ℂ)

theorem isDerivation_xd (p : Equiv.Perm (Fin 6)) (α : Fin 6 → ℤ) :
    IsDerivation (chi 1) (chi p) (xd p α) := isDerivation_derivOf _ _

theorem xd_U (p : Equiv.Perm (Fin 6)) (α : Fin 6 → ℤ) (i j : Fin 6) :
    xd p α (U i j) = dmat p α i j := derivOf_U _ _ _ _

theorem IsDerivation.zero {α β : Fn} : IsDerivation α β 0 := by intro f g; simp

abbrev CycleCondition (p q r : Equiv.Perm (Fin 6)) (α β : Fin 6 → ℤ) : Prop :=
  ∀ i j, ∑ k, (if p k = i then (1 : ℤ) else 0) * dmat q α k j
    + ∑ k, dmat r β i k * (if p j = k then 1 else 0) = 0

theorem conv_cancel {p q r h : Equiv.Perm (Fin 6)} {α β : Fin 6 → ℤ} (hpq : p * q = h)
    (hrp : r * p = h) (hc : CycleCondition p q r α β) :
    conv (chi p) (xd q α) + conv (xd r β) (chi p) = 0 := by
  have h₁ := isDerivation_chi_conv (isDerivation_xd q α) p
  have h₂ := isDerivation_conv_chi (isDerivation_xd r β) p
  rw [mul_one, hpq] at h₁
  rw [one_mul, hrp] at h₂
  refine eq_of_isDerivation (chi_one p) (chi_one h) (h₁.add h₂) IsDerivation.zero fun i j => ?_
  have := congrArg (fun z : ℤ => (z : ℂ)) (hc i j)
  push_cast at this
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, conv_U, chi_U, xd_U] using this

theorem conv_xd_diag (p q : Equiv.Perm (Fin 6)) (α β : Fin 6 → ℤ) (z : Fin 6) :
    conv (xd p α) (xd q β) (U z z) = ((∑ k, dmat p α z k * dmat q β k z : ℤ) : ℂ) := by
  simp [conv_U, xd_U]

def diag (p q : Equiv.Perm (Fin 6)) (α β : Fin 6 → ℤ) (z : Fin 6) : ℤ :=
  ∑ k, dmat p α z k * dmat q β k z

theorem bracket {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    {p₁ p₂ p₃ p₄ h : Equiv.Perm (Fin 6)} {α₁ α₂ α₃ α₄ : Fin 6 → ℤ}
    (h₁₂ : p₁ * p₂ = h) (h₂₃ : p₂ * p₃ = h) (h₃₄ : p₃ * p₄ = h) (h₄₁ : p₄ * p₁ = h)
    (hc₁ : CycleCondition p₁ p₂ p₄ α₂ α₄) (hc₂ : CycleCondition p₂ p₃ p₁ α₃ α₁)
    (hc₃ : CycleCondition p₃ p₄ p₂ α₄ α₂) (hc₄ : CycleCondition p₄ p₁ p₃ α₁ α₃)
    (hd : diag p₁ p₂ α₁ α₂ 2 + diag p₂ p₃ α₂ α₃ 2 + diag p₃ p₄ α₃ α₄ 2 + diag p₄ p₁ α₄ α₁ 2 ≠
      diag p₁ p₂ α₁ α₂ 4 + diag p₂ p₃ α₂ α₃ 4 + diag p₃ p₄ α₃ α₄ 4 + diag p₄ p₁ α₄ α₁ 4)
    (k₁ : Kills M (xd p₁ α₁)) (k₂ : Kills M (xd p₂ α₂)) (k₃ : Kills M (xd p₃ α₃))
    (k₄ : Kills M (xd p₄ α₄)) :
    ∃ y, IsDerivation (chi 1) (chi h) y ∧ Kills M y ∧ y (U 2 2) ≠ y (U 4 4) := by
  refine ⟨_, cyclic_bracket h₁₂ h₂₃ h₃₄ h₄₁ (isDerivation_xd _ _) (isDerivation_xd _ _)
    (isDerivation_xd _ _) (isDerivation_xd _ _) (conv_cancel h₁₂ h₄₁ hc₁)
    (conv_cancel h₂₃ h₁₂ hc₂) (conv_cancel h₃₄ h₂₃ hc₃) (conv_cancel h₄₁ h₃₄ hc₄), ?_, ?_⟩
  · intro f hf
    simp only [LinearMap.add_apply, kills_conv hΔ k₁ k₂ f hf, kills_conv hΔ k₂ k₃ f hf,
      kills_conv hΔ k₃ k₄ f hf, kills_conv hΔ k₄ k₁ f hf, add_zero]
  · simp only [LinearMap.add_apply, conv_xd_diag]
    exact_mod_cast hd

def swap3456 : Equiv.Perm (Fin 6) := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4] (by decide) (by decide)

def p2₁ : Equiv.Perm (Fin 6) := mkPerm ![1, 0, 4, 5, 2, 3] ![1, 0, 4, 5, 2, 3] (by decide) (by decide)
def p2₂ : Equiv.Perm (Fin 6) := mkPerm ![1, 0, 5, 4, 3, 2] ![1, 0, 5, 4, 3, 2] (by decide) (by decide)
def α2₁ : Fin 6 → ℤ := ![0, 0, 1, -1, 1, -1]
def α2₂ : Fin 6 → ℤ := ![0, 0, 1, -1, -1, 1]

def p3₁ : Equiv.Perm (Fin 6) := mkPerm ![2, 3, 4, 5, 0, 1] ![4, 5, 0, 1, 2, 3] (by decide) (by decide)
def p3₂ : Equiv.Perm (Fin 6) := mkPerm ![4, 5, 1, 0, 3, 2] ![3, 2, 5, 4, 0, 1] (by decide) (by decide)
def p3₃ : Equiv.Perm (Fin 6) := mkPerm ![3, 2, 4, 5, 1, 0] ![5, 4, 1, 0, 2, 3] (by decide) (by decide)
def p3₄ : Equiv.Perm (Fin 6) := mkPerm ![5, 4, 0, 1, 3, 2] ![2, 3, 5, 4, 1, 0] (by decide) (by decide)
def α3₁ : Fin 6 → ℤ := ![1, 0, 1, 0, 1, 0]
def α3₂ : Fin 6 → ℤ := ![1, 0, 0, 1, 1, 0]
def α3₃ : Fin 6 → ℤ := ![-1, 0, 0, -1, 0, -1]
def α3₄ : Fin 6 → ℤ := ![-1, 0, -1, 0, 0, -1]

def p4₁ : Equiv.Perm (Fin 6) := mkPerm ![1, 2, 4, 5, 0, 3] ![4, 0, 1, 5, 2, 3] (by decide) (by decide)
def p4₂ : Equiv.Perm (Fin 6) := mkPerm ![4, 0, 5, 1, 3, 2] ![1, 3, 5, 4, 0, 2] (by decide) (by decide)
def p4₃ : Equiv.Perm (Fin 6) := mkPerm ![1, 3, 4, 5, 2, 0] ![5, 0, 4, 1, 2, 3] (by decide) (by decide)
def p4₄ : Equiv.Perm (Fin 6) := mkPerm ![5, 0, 1, 4, 3, 2] ![1, 2, 5, 4, 3, 0] (by decide) (by decide)
def α4₁ : Fin 6 → ℤ := ![1, 1, 1, 0, 1, 0]
def α4₂ : Fin 6 → ℤ := ![1, 1, 0, 1, 1, 0]
def α4₃ : Fin 6 → ℤ := ![-1, -1, 0, -1, 0, -1]
def α4₄ : Fin 6 → ℤ := ![-1, -1, -1, 0, 0, -1]

theorem perm_eq {p q h : Equiv.Perm (Fin 6)} (H : ∀ x, p (q x) = h x) : p * q = h := Equiv.ext H

theorem bracket_2_3 {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    (k₁ : Kills M (xd p2₁ α2₁)) (k₂ : Kills M (xd p2₂ α2₂)) :
    ∃ y, IsDerivation (chi 1) (chi swap3456) y ∧ Kills M y ∧ y (U 2 2) ≠ y (U 4 4) :=
  bracket (p₁ := p2₁) (p₂ := p2₂) (p₃ := p2₁) (p₄ := p2₂) (h := swap3456) (α₁ := α2₁)
    (α₂ := α2₂) (α₃ := α2₁) (α₄ := α2₂) hΔ (perm_eq (by decide)) (perm_eq (by decide)) (perm_eq (by decide))
    (perm_eq (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) k₁ k₂ k₁ k₂

theorem bracket_3_3 {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    (k₁ : Kills M (xd p3₁ α3₁)) (k₂ : Kills M (xd p3₂ α3₂)) (k₃ : Kills M (xd p3₃ α3₃))
    (k₄ : Kills M (xd p3₄ α3₄)) :
    ∃ y, IsDerivation (chi 1) (chi swap3456) y ∧ Kills M y ∧ y (U 2 2) ≠ y (U 4 4) :=
  bracket (p₁ := p3₁) (p₂ := p3₂) (p₃ := p3₃) (p₄ := p3₄) (h := swap3456) (α₁ := α3₁)
    (α₂ := α3₂) (α₃ := α3₃) (α₄ := α3₄) hΔ (perm_eq (by decide)) (perm_eq (by decide)) (perm_eq (by decide))
    (perm_eq (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) k₁ k₂ k₃ k₄

theorem bracket_4_2 {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    (k₁ : Kills M (xd p4₁ α4₁)) (k₂ : Kills M (xd p4₂ α4₂)) (k₃ : Kills M (xd p4₃ α4₃))
    (k₄ : Kills M (xd p4₄ α4₄)) :
    ∃ y, IsDerivation (chi 1) (chi swap3456) y ∧ Kills M y ∧ y (U 2 2) ≠ y (U 4 4) :=
  bracket (p₁ := p4₁) (p₂ := p4₂) (p₃ := p4₃) (p₄ := p4₄) (h := swap3456) (α₁ := α4₁)
    (α₂ := α4₂) (α₃ := α4₃) (α₄ := α4₄) hΔ (perm_eq (by decide)) (perm_eq (by decide)) (perm_eq (by decide))
    (perm_eq (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) k₁ k₂ k₃ k₄


noncomputable def conj (σ σ' : Equiv.Perm (Fin 6)) (δ : Fn) : Fn := conv (chi σ) (conv δ (chi σ'))

theorem isDerivation_conj {r q : Equiv.Perm (Fin 6)} {δ : Fn} (hδ : IsDerivation (chi r) (chi q) δ)
    (σ σ' : Equiv.Perm (Fin 6)) :
    IsDerivation (chi (σ * (r * σ'))) (chi (σ * (q * σ'))) (conj σ σ' δ) :=
  isDerivation_chi_conv (isDerivation_conv_chi hδ σ') σ

theorem conj_U {σ σ' : Equiv.Perm (Fin 6)} (h₁ : ∀ x, σ (σ' x) = x) (h₂ : ∀ x, σ' (σ x) = x)
    (δ : Fn) (i j : Fin 6) : conj σ σ' δ (U i j) = δ (U (σ' i) (σ' j)) := by
  have hiff : ∀ k, σ k = i ↔ k = σ' i := fun k => ⟨fun h => by rw [← h, h₂], fun h => by rw [h, h₁]⟩
  simp only [conj, conv_U, chi_U, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']

theorem kills_conj {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    (hS : M.ContainsSym) {δ : Fn} (hk : Kills M δ) (σ σ' : Equiv.Perm (Fin 6)) :
    Kills M (conj σ σ' δ) :=
  kills_conv hΔ (kills_chi hS σ) (kills_conv hΔ hk (kills_chi hS σ'))

theorem kills_comb {B : Type} [CStarAlgebra B] {M : MagicUnitary B} {x y : Fn} (a b : ℂ)
    (hx : Kills M x) (hy : Kills M y) : Kills M (a • x + b • y) := fun f hf => by
  simp [hx f hf, hy f hf]

theorem IsDerivation.comb {α β x y : Fn} (hx : IsDerivation α β x) (hy : IsDerivation α β y)
    (a b : ℂ) : IsDerivation α β (a • x + b • y) := by
  intro f g; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx f g, hy f g]
  ring

theorem isDerivation_inner (g : Equiv.Perm (Fin 6)) :
    IsDerivation (chi 1) (chi g) (chi 1 - chi g) := by
  intro f f'; simp only [LinearMap.sub_apply, chi_mul]; ring

section Classification

variable {B : Type} [CStarAlgebra B] {M : MagicUnitary B} {g : Equiv.Perm (Fin 6)} {δ : Fn}
  (hδ : IsDerivation (chi 1) (chi g) δ) (hk : Kills M δ)
include hδ hk

theorem deriv_ip (i j : Fin 6) :
    δ (U i j) * (chi 1 (U i j) + chi g (U i j) - 1) = 0 := by
  have h := hk _ (M.eval_eq_zero_of_mem_I6 (mem_I6 (IsRelation.ip i j)))
  rw [ip, map_sub, hδ] at h
  linear_combination h

theorem deriv_zero {i j : Fin 6} (hji : j ≠ i) (hgj : g j ≠ i) : δ (U i j) = 0 := by
  simpa [chi_U, hji, hgj] using deriv_ip hδ hk i j

theorem deriv_fix {i : Fin 6} (hgi : g i = i) : δ (U i i) = 0 := by
  simpa [chi_U, hgi] using deriv_ip hδ hk i i

theorem deriv_off {j : Fin 6} (hj : g j ≠ j) : δ (U (g j) j) = -δ (U j j) := by
  have h := hk _ (M.eval_eq_zero_of_mem_I6 (mem_I6 (IsRelation.cs j)))
  rw [cs, map_sub, map_sum, hδ.map_one (chi_one 1) (chi_one g), sub_zero,
    Finset.sum_eq_add j (g j) (Ne.symm hj) (fun c _ hc => deriv_zero hδ hk (Ne.symm hc.1) ?_)
      (by simp) (by simp)] at h
  · linear_combination h
  · intro h'; exact hc.2 h'.symm

theorem deriv_cycle {j : Fin 6} (hj : g j ≠ j) : δ (U (g j) (g j)) = δ (U j j) := by
  have h := hk _ (M.eval_eq_zero_of_mem_I6 (mem_I6 (IsRelation.rs (g j))))
  rw [rs, map_sub, map_sum, hδ.map_one (chi_one 1) (chi_one g), sub_zero,
    Finset.sum_eq_add (g j) j hj (fun c _ hc => deriv_zero hδ hk hc.1 ?_) (by simp) (by simp)] at h
  · linear_combination h - deriv_off hδ hk hj
  · intro h'; exact hc.2 (g.injective h')

theorem deriv_formula (i j : Fin 6) :
    δ (U i j) = δ (U i i) * ((if i = j then 1 else 0) - (if g j = i then 1 else 0)) := by
  by_cases hij : i = j
  · subst hij
    by_cases hgi : g i = i
    · simp [hgi, deriv_fix hδ hk hgi]
    · simp [hgi]
  · by_cases hgj : g j = i
    · subst hgj
      have hj : g j ≠ j := fun h => hij h
      simp [hij, deriv_off hδ hk hj, deriv_cycle hδ hk hj]
    · simp [hij, hgj, deriv_zero hδ hk (Ne.symm hij) hgj]

theorem inner_of_const {c : ℂ} (hc : ∀ i, g i ≠ i → δ (U i i) = c) : δ = c • (chi 1 - chi g) := by
  have hinner : IsDerivation (chi 1) (chi g) (c • (chi 1 - chi g)) := by
    simpa using (isDerivation_inner g).comb (isDerivation_inner g) c 0
  refine eq_of_isDerivation (chi_one 1) (chi_one g) hδ hinner fun i j => ?_
  rw [deriv_formula hδ hk]
  by_cases hgi : g i = i
  · rw [deriv_fix hδ hk hgi]
    by_cases hij : i = j
    · subst hij; simp [hgi]
    · have : g j ≠ i := fun h => hij (g.injective (h.trans hgi.symm)).symm
      simp [hij, this, Ne.symm hij]
  · simp [hc i hgi, chi_U, eq_comm]

end Classification

def FixRigid {B : Type} [CStarAlgebra B] (M : MagicUnitary B) : Prop :=
  ∀ y, IsDerivation (chi 1) (chi swap3456) y → Kills M y → ∃ c : ℂ, y = c • (chi 1 - chi swap3456)

theorem false_of_bracket {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hFix : FixRigid M)
    (h : ∃ y, IsDerivation (chi 1) (chi swap3456) y ∧ Kills M y ∧ y (U 2 2) ≠ y (U 4 4)) : False := by
  obtain ⟨y, hy, hky, hne⟩ := h
  obtain ⟨c, rfl⟩ := hFix y hy hky
  apply hne
  simp [swap3456, mkPerm]


theorem inner_U (g : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    (chi 1 - chi g) (U i j) = (if i = j then 1 else 0) - (if g j = i then 1 else 0) := by
  simp [chi_U, eq_comm]

theorem xd_eq_comb {B : Type} [CStarAlgebra B] {M : MagicUnitary B} {p : Equiv.Perm (Fin 6)}
    {α : Fin 6 → ℤ} {δ δ' : Fn} (hδ : IsDerivation (chi 1) (chi p) δ) (hk : Kills M δ)
    (hδ' : IsDerivation (chi 1) (chi p) δ') (hk' : Kills M δ') (a b : ℂ)
    (hval : ∀ i, (α i : ℂ) = a * δ (U i i) + b * δ' (U i i)) : xd p α = a • δ + b • δ' := by
  refine eq_of_isDerivation (chi_one 1) (chi_one p) (isDerivation_xd p α) (hδ.comb hδ' a b)
    fun i j => ?_
  simp only [xd_U, dmat, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [deriv_formula hδ hk i j, deriv_formula hδ' hk' i j]
  push_cast
  rw [hval i]
  ring

theorem kills_xd_of_comb {B : Type} [CStarAlgebra B] {M : MagicUnitary B}
    {p : Equiv.Perm (Fin 6)} {α : Fin 6 → ℤ} {δ δ' : Fn} (hδ : IsDerivation (chi 1) (chi p) δ)
    (hk : Kills M δ) (hδ' : IsDerivation (chi 1) (chi p) δ') (hk' : Kills M δ') (a b : ℂ)
    (hval : ∀ i, (α i : ℂ) = a * δ (U i i) + b * δ' (U i i)) : Kills M (xd p α) := by
  rw [xd_eq_comb hδ hk hδ' hk' a b hval]; exact kills_comb a b hk hk'

theorem conj_derivation {p σ σ' : Equiv.Perm (Fin 6)} {δ : Fn}
    (hδ : IsDerivation (chi 1) (chi p) δ) (h₁ : σ * σ' = 1) (h₂ : σ * (p * σ') = p) :
    IsDerivation (chi 1) (chi p) (conj σ σ' δ) := by
  have h := isDerivation_conj hδ σ σ'
  rwa [one_mul, h₁, h₂] at h

theorem inner_derivation_kills {B : Type} [CStarAlgebra B] {M : MagicUnitary B}
    (hS : M.ContainsSym) (p : Equiv.Perm (Fin 6)) :
    IsDerivation (chi 1) (chi p) (chi 1 - chi p) ∧ Kills M (chi 1 - chi p) := by
  refine ⟨isDerivation_inner p, fun f hf => ?_⟩
  simp [kills_chi hS 1 f hf, kills_chi hS p f hf]

def swapPair : Equiv.Perm (Fin 6) := mkPerm ![2, 4, 0, 3, 1, 5] ![2, 4, 0, 3, 1, 5] (by decide) (by decide)

section Spanning

variable {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
  (hS : M.ContainsSym)
include hΔ hS

theorem span_2_core {δ : Fn} (hδ : IsDerivation (chi 1) (chi p2₁) δ) (hk : Kills M δ)
    (hne : δ (U 2 2) ≠ δ (U 3 3)) : Kills M (xd p2₁ α2₁) := by
  have hδ'' := conj_derivation (σ := swap3456) (σ' := swap3456) hδ (Equiv.ext (by decide))
    (Equiv.ext (by decide))
  have hk'' := kills_conj hΔ hS hk swap3456 swap3456
  have hU : ∀ i, conj swap3456 swap3456 δ (U i i) = δ (U (swap3456 i) (swap3456 i)) :=
    fun i => conj_U (by decide) (by decide) δ i i
  have c0 : δ (U 1 1) = δ (U 0 0) := deriv_cycle hδ hk (j := 0) (by decide)
  have c2 : δ (U 4 4) = δ (U 2 2) := deriv_cycle hδ hk (j := 2) (by decide)
  have c3 : δ (U 5 5) = δ (U 3 3) := deriv_cycle hδ hk (j := 3) (by decide)
  have hd : δ (U 2 2) - δ (U 3 3) ≠ 0 := sub_ne_zero.2 hne
  refine kills_xd_of_comb hδ hk hδ'' hk'' (1 / (δ (U 2 2) - δ (U 3 3)))
    (-(1 / (δ (U 2 2) - δ (U 3 3)))) fun i => ?_
  rw [hU]
  fin_cases i <;> simp [α2₁, swap3456, mkPerm, c0, c2, c3] <;> field_simp <;> ring

theorem span_2 {δ : Fn} (hδ : IsDerivation (chi 1) (chi p2₁) δ) (hk : Kills M δ)
    (hni : ∃ i j, δ (U i i) ≠ δ (U j j)) : Kills M (xd p2₁ α2₁) := by
  have c0 : δ (U 1 1) = δ (U 0 0) := deriv_cycle hδ hk (j := 0) (by decide)
  have c2 : δ (U 4 4) = δ (U 2 2) := deriv_cycle hδ hk (j := 2) (by decide)
  have c3 : δ (U 5 5) = δ (U 3 3) := deriv_cycle hδ hk (j := 3) (by decide)
  by_cases hyz : δ (U 2 2) = δ (U 3 3)
  · have hδt := conj_derivation (σ := swapPair) (σ' := swapPair) hδ (Equiv.ext (by decide))
      (Equiv.ext (by decide))
    refine span_2_core hΔ hS hδt (kills_conj hΔ hS hk swapPair swapPair) ?_
    rw [conj_U (by decide) (by decide), conj_U (by decide) (by decide)]
    obtain ⟨i, j, hij⟩ := hni
    have hval : ∀ k, δ (U k k) = δ (U 0 0) ∨ δ (U k k) = δ (U 2 2) := by
      intro k; fin_cases k <;> simp [c0, c2, c3, hyz]
    intro h
    simp [swapPair, mkPerm, ← hyz] at h
    rcases hval i with hi | hi <;> rcases hval j with hj | hj <;> simp_all
  · exact span_2_core hΔ hS hδ hk hyz

omit hΔ in
theorem span_3 {δ : Fn} (hδ : IsDerivation (chi 1) (chi p3₁) δ) (hk : Kills M δ)
    (hni : ∃ i j, δ (U i i) ≠ δ (U j j)) : Kills M (xd p3₁ α3₁) := by
  have c0 : δ (U 2 2) = δ (U 0 0) := deriv_cycle hδ hk (j := 0) (by decide)
  have c2 : δ (U 4 4) = δ (U 2 2) := deriv_cycle hδ hk (j := 2) (by decide)
  have c1 : δ (U 3 3) = δ (U 1 1) := deriv_cycle hδ hk (j := 1) (by decide)
  have c3 : δ (U 5 5) = δ (U 3 3) := deriv_cycle hδ hk (j := 3) (by decide)
  have hne : δ (U 0 0) - δ (U 1 1) ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hni
    have hval : ∀ k, δ (U k k) = δ (U 0 0) ∨ δ (U k k) = δ (U 1 1) := by
      intro k; fin_cases k <;> simp [c0, c1, c2, c3]
    intro h
    have huv := sub_eq_zero.1 h
    rcases hval i with hi | hi <;> rcases hval j with hj | hj <;> exact hij (by simp [hi, hj, huv])
  obtain ⟨hin, hkin⟩ := inner_derivation_kills hS p3₁ (M := M)
  refine kills_xd_of_comb hδ hk hin hkin (1 / (δ (U 0 0) - δ (U 1 1)))
    (-(δ (U 1 1) / (δ (U 0 0) - δ (U 1 1)))) fun i => ?_
  rw [inner_U]
  fin_cases i <;> simp [α3₁, p3₁, mkPerm, c0, c1, c2, c3] <;> field_simp <;> ring

omit hΔ in
theorem span_4 {δ : Fn} (hδ : IsDerivation (chi 1) (chi p4₁) δ) (hk : Kills M δ)
    (hni : ∃ i j, δ (U i i) ≠ δ (U j j)) : Kills M (xd p4₁ α4₁) := by
  have c0 : δ (U 1 1) = δ (U 0 0) := deriv_cycle hδ hk (j := 0) (by decide)
  have c1 : δ (U 2 2) = δ (U 1 1) := deriv_cycle hδ hk (j := 1) (by decide)
  have c2 : δ (U 4 4) = δ (U 2 2) := deriv_cycle hδ hk (j := 2) (by decide)
  have c3 : δ (U 5 5) = δ (U 3 3) := deriv_cycle hδ hk (j := 3) (by decide)
  have hne : δ (U 0 0) - δ (U 3 3) ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hni
    have hval : ∀ k, δ (U k k) = δ (U 0 0) ∨ δ (U k k) = δ (U 3 3) := by
      intro k; fin_cases k <;> simp [c0, c1, c2, c3]
    intro h
    have huv := sub_eq_zero.1 h
    rcases hval i with hi | hi <;> rcases hval j with hj | hj <;> exact hij (by simp [hi, hj, huv])
  obtain ⟨hin, hkin⟩ := inner_derivation_kills hS p4₁ (M := M)
  refine kills_xd_of_comb hδ hk hin hkin (1 / (δ (U 0 0) - δ (U 3 3)))
    (-(δ (U 3 3) / (δ (U 0 0) - δ (U 3 3)))) fun i => ?_
  rw [inner_U]
  fin_cases i <;> simp [α4₁, p4₁, mkPerm, c0, c1, c2, c3] <;> field_simp <;> ring

theorem kills_xd_transport {p q σ σ' : Equiv.Perm (Fin 6)} {α β : Fin 6 → ℤ} (sgn : ℤ)
    (h₁ : ∀ x, σ (σ' x) = x) (h₂ : ∀ x, σ' (σ x) = x) (hone : σ * (1 * σ') = 1)
    (hpq : σ * (p * σ') = q) (hval : ∀ i j, dmat q β i j = sgn * dmat p α (σ' i) (σ' j))
    (hk : Kills M (xd p α)) : Kills M (xd q β) := by
  have hc := isDerivation_conj (isDerivation_xd p α) σ σ'
  rw [hone, hpq] at hc
  have heq : xd q β = (sgn : ℂ) • conj σ σ' (xd p α) + (0 : ℂ) • conj σ σ' (xd p α) := by
    refine eq_of_isDerivation (chi_one 1) (chi_one q) (isDerivation_xd q β) (hc.comb hc _ _)
      fun i j => ?_
    simp only [xd_U, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, conj_U h₁ h₂,
      zero_mul, add_zero]
    exact_mod_cast hval i j
  rw [heq]
  exact kills_comb _ _ (kills_conj hΔ hS hk σ σ') (kills_conj hΔ hS hk σ σ')

end Spanning

theorem not_inner_witness {B : Type} [CStarAlgebra B] {M : MagicUnitary B}
    {g : Equiv.Perm (Fin 6)} {δ : Fn} (hδ : IsDerivation (chi 1) (chi g) δ) (hk : Kills M δ)
    (hni : ¬ ∃ c : ℂ, δ = c • (chi 1 - chi g)) : ∃ i j, δ (U i i) ≠ δ (U j j) := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  exact hni ⟨δ (U 0 0), inner_of_const hδ hk fun i _ => h i 0⟩

theorem witness_conj {c : Equiv.Perm (Fin 6)} {δ : Fn} (h : ∃ i j, δ (U i i) ≠ δ (U j j)) :
    ∃ i j, conj c c⁻¹ δ (U i i) ≠ conj c c⁻¹ δ (U j j) := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨c i, c j, ?_⟩
  rw [conj_U (fun x => by simp) (fun x => by simp), conj_U (fun x => by simp) (fun x => by simp)]
  simpa using hij

theorem conj_to {g p : Equiv.Perm (Fin 6)} {c : Equiv.Perm (Fin 6)} (hc : c * g * c⁻¹ = p)
    {δ : Fn} (hδ : IsDerivation (chi 1) (chi g) δ) :
    IsDerivation (chi 1) (chi p) (conj c c⁻¹ δ) := by
  have := isDerivation_conj hδ c c⁻¹
  rwa [one_mul, mul_inv_cancel, ← mul_assoc, hc] at this

theorem formal_rigidity {B : Type} [CStarAlgebra B] {M : MagicUnitary B} (hΔ : M.HasCoproduct)
    (hS : M.ContainsSym) (hFix : FixRigid M) {g : Equiv.Perm (Fin 6)}
    (hg : IsConj g p2₁ ∨ IsConj g p3₁ ∨ IsConj g p4₁) {δ : Fn}
    (hδ : IsDerivation (chi 1) (chi g) δ) (hk : Kills M δ) :
    ∃ c : ℂ, δ = c • (chi 1 - chi g) := by
  by_contra hni
  have hw := not_inner_witness hδ hk hni
  rcases hg with hg | hg | hg <;> obtain ⟨c, hc⟩ := isConj_iff.1 hg
  · have k₁ := span_2 hΔ hS (conj_to hc hδ) (kills_conj hΔ hS hk c c⁻¹) (witness_conj hw)
    have k₂ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4]
      (by decide) (by decide)) (σ' := mkPerm ![0, 1, 2, 3, 5, 4] ![0, 1, 2, 3, 5, 4]
      (by decide) (by decide)) (p := p2₁) (q := p2₂) (α := α2₁) (β := α2₂) 1 (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    exact false_of_bracket hFix (bracket_2_3 hΔ k₁ k₂)
  · have k₁ := span_3 hS (conj_to hc hδ) (kills_conj hΔ hS hk c c⁻¹) (witness_conj hw)
    have k₂ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 1, 4, 5, 3, 2] ![0, 1, 5, 4, 2, 3]
      (by decide) (by decide)) (σ' := mkPerm ![0, 1, 5, 4, 2, 3] ![0, 1, 4, 5, 3, 2]
      (by decide) (by decide)) (p := p3₁) (q := p3₂) (α := α3₁) (β := α3₂) 1 (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    have k₃ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4]
      (by decide) (by decide)) (σ' := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4]
      (by decide) (by decide)) (p := p3₁) (q := p3₃) (α := α3₁) (β := α3₃) (-1) (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    have k₄ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 1, 5, 4, 2, 3] ![0, 1, 4, 5, 3, 2]
      (by decide) (by decide)) (σ' := mkPerm ![0, 1, 4, 5, 3, 2] ![0, 1, 5, 4, 2, 3]
      (by decide) (by decide)) (p := p3₁) (q := p3₄) (α := α3₁) (β := α3₄) (-1) (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    exact false_of_bracket hFix (bracket_3_3 hΔ k₁ k₂ k₃ k₄)
  · have k₁ := span_4 hS (conj_to hc hδ) (kills_conj hΔ hS hk c c⁻¹) (witness_conj hw)
    have k₂ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 4, 3, 2, 1, 5] ![0, 4, 3, 2, 1, 5]
      (by decide) (by decide)) (σ' := mkPerm ![0, 4, 3, 2, 1, 5] ![0, 4, 3, 2, 1, 5]
      (by decide) (by decide)) (p := p4₁) (q := p4₂) (α := α4₁) (β := α4₂) 1 (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    have k₃ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4]
      (by decide) (by decide)) (σ' := mkPerm ![0, 1, 3, 2, 5, 4] ![0, 1, 3, 2, 5, 4]
      (by decide) (by decide)) (p := p4₁) (q := p4₃) (α := α4₁) (β := α4₃) (-1) (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    have k₄ := kills_xd_transport hΔ hS (σ := mkPerm ![0, 5, 2, 3, 1, 4] ![0, 4, 2, 3, 5, 1]
      (by decide) (by decide)) (σ' := mkPerm ![0, 4, 2, 3, 5, 1] ![0, 5, 2, 3, 1, 4]
      (by decide) (by decide)) (p := p4₁) (q := p4₄) (α := α4₁) (β := α4₄) (-1) (by decide)
      (by decide) (Equiv.ext (by decide)) (Equiv.ext (by decide)) (by decide) k₁
    exact false_of_bracket hFix (bracket_4_2 hΔ k₁ k₂ k₃ k₄)

end MaxQSub

