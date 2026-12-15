import MaxQSub.General.Cited.HaarState.Statement
import MaxQSub.General.Closure
import MaxQSub.General.Cited.HaarState.States
import Mathlib.Analysis.Matrix.Order

namespace MaxQSub.General

open scoped TensorProduct ComplexOrder Matrix

variable {N : ℕ}

def monomial : Word N → Word N → Poly N
  | [], [] => 1
  | i :: I, j :: J => FreeAlgebra.ι ℂ (i, j) * monomial I J
  | _, _ => 0

theorem monomial_of_length_ne {I J : Word N} (h : I.length ≠ J.length) : monomial I J = 0 := by
  induction I generalizing J with
  | nil => cases J <;> simp_all [monomial]
  | cons i I ih => cases J <;> simp_all [monomial]

theorem monomial_append {I J : Word N} (h : I.length = J.length) (I' J' : Word N) :
    monomial (I ++ I') (J ++ J') = monomial I J * monomial I' J' := by
  induction I generalizing J with
  | nil => cases J <;> simp_all [monomial]
  | cons i I ih => cases J <;> simp_all [monomial, mul_assoc]

theorem monomial_mul_mem (I J I' J' : Word N) :
    monomial I J * monomial I' J' ∈
      Submodule.span ℂ (Set.range fun p : Word N × Word N => monomial p.1 p.2) := by
  by_cases h : I.length = J.length
  · rw [← monomial_append h]
    exact Submodule.subset_span ⟨(I ++ I', J ++ J'), rfl⟩
  · rw [monomial_of_length_ne h, zero_mul]
    exact zero_mem _

theorem span_monomial :
    Submodule.span ℂ (Set.range fun p : Word N × Word N => monomial p.1 p.2) = ⊤ := by
  suffices h : ∀ f : Poly N,
      f ∈ Submodule.span ℂ (Set.range fun p : Word N × Word N => monomial p.1 p.2) from
    eq_top_iff.2 fun f _ => h f
  intro f
  induction f using FreeAlgebra.induction with
  | grade0 c =>
    rw [Algebra.algebraMap_eq_smul_one, show (1 : Poly N) = monomial [] [] from rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨([], []), rfl⟩)
  | grade1 x => exact Submodule.subset_span ⟨([x.1], [x.2]), by simp [monomial]⟩
  | mul f g hf hg =>
    have := Submodule.mul_mem_mul hf hg
    rw [Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
    exact monomial_mul_mem _ _ _ _
  | add f g hf hg => exact add_mem hf hg

theorem linearMap_ext_monomial {V : Type*} [AddCommGroup V] [Module ℂ V] {F G : Poly N →ₗ[ℂ] V}
    (h : ∀ I J : Word N, I.length = J.length → F (monomial I J) = G (monomial I J)) : F = G := by
  refine LinearMap.ext_on_range span_monomial fun p => ?_
  by_cases hp : p.1.length = p.2.length
  · exact h _ _ hp
  · simp [monomial_of_length_ne hp]

theorem exists_monomial_sum (f : Poly N) : ∃ s : Finset (Word N × Word N), ∃ c : Word N × Word N → ℂ,
    (∀ p ∈ s, p.1.length = p.2.length) ∧ f = ∑ p ∈ s, c p • monomial p.1 p.2 := by
  classical
  have hmem : f ∈ Submodule.span ℂ (Set.range fun p : Word N × Word N => monomial p.1 p.2) := by
    rw [span_monomial]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  refine ⟨c.support.filter fun p => p.1.length = p.2.length, c,
    fun p hp => (Finset.mem_filter.1 hp).2, ?_⟩
  rw [← hc, Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not c.support
    (fun p => p.1.length = p.2.length), add_eq_left]
  exact Finset.sum_eq_zero fun p hp => by
    rw [monomial_of_length_ne (Finset.mem_filter.1 hp).2, smul_zero]

def wordShift (x : Fin N × Fin N) : Module.End ℂ (Kernel N) where
  toFun T I J := T (I ++ [x.1]) (J ++ [x.2])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lift_wordShift_monomial {I J : Word N} (h : I.length = J.length) (T : Kernel N) (K L : Word N) :
    FreeAlgebra.lift ℂ wordShift (monomial I J) T K L = T (K ++ I) (L ++ J) := by
  induction I generalizing J K L with
  | nil => cases J <;> simp_all [monomial]
  | cons i I ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      simp only [monomial, map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_eq_comp,
        LinearMap.comp_apply]
      rw [show wordShift (i, j) (FreeAlgebra.lift ℂ wordShift (monomial I J) T) K L =
        FreeAlgebra.lift ℂ wordShift (monomial I J) T (K ++ [i]) (L ++ [j]) from rfl,
        ih (by simpa using h)]
      simp

noncomputable def kernelFunctional (X : Kernel N) : Poly N →ₗ[ℂ] ℂ where
  toFun f := FreeAlgebra.lift ℂ wordShift f X [] []
  map_add' f g := by simp
  map_smul' c f := by simp

theorem kernelFunctional_monomial (X : Kernel N) {I J : Word N} (h : I.length = J.length) :
    kernelFunctional X (monomial I J) = X I J := by
  simp [kernelFunctional, lift_wordShift_monomial h]

theorem coproduct_monomial {I J : Word N} (h : I.length = J.length) :
    coproduct (monomial I J) =
      ∑ K ∈ words N I.length, monomial I K ⊗ₜ[ℂ] monomial K J := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil => simp [monomial, sum_words_zero, Algebra.TensorProduct.one_def]
    | cons => simp at h
  | cons i I ih =>
    cases J with
    | nil => simp at h
    | cons j J =>
      rw [monomial, map_mul, ih (by simpa using h), List.length_cons, sum_words_succ]
      simp only [coproduct, FreeAlgebra.lift_ι_apply, Finset.sum_mul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, monomial]
      exact Finset.sum_comm

def kernelConv (X Y : Kernel N) : Kernel N := fun I J => ∑ K ∈ words N I.length, X I K * Y K J

def diagKernel : Kernel N := fun I J => if I = J then 1 else 0

def wordGram (X : Kernel N) {ι : Type*} (I J : ι → Word N) : Matrix ι ι ℂ :=
  fun a b => X ((I a).reverse ++ I b) ((J a).reverse ++ J b)

def IsPositiveKernel (X : Kernel N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (I J : ι → Word N), (∀ a, (I a).length = (J a).length) →
    (wordGram X I J).PosSemidef

theorem isPositiveKernel_diagKernel : IsPositiveKernel (diagKernel (N := N)) := by
  intro ι _ I J hIJ
  classical
  let v : Matrix ι Unit ℂ := Matrix.of fun a _ => if I a = J a then 1 else 0
  convert Matrix.posSemidef_self_mul_conjTranspose v using 1
  ext a b
  rw [Matrix.mul_apply]
  simp only [wordGram, diagKernel, Matrix.conjTranspose_apply, v, Matrix.of_apply,
    Finset.univ_unique, Finset.sum_singleton]
  have key : (I a).reverse ++ I b = (J a).reverse ++ J b ↔ I a = J a ∧ I b = J b := by
    refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [hIJ a])
    exact ⟨List.reverse_injective h₁, h₂⟩
  by_cases h₁ : I a = J a <;> by_cases h₂ : I b = J b <;> simp [key, h₁, h₂]

theorem IsPositiveKernel.conv {X Y : Kernel N} (hX : IsPositiveKernel X)
    (hY : IsPositiveKernel Y) : IsPositiveKernel (kernelConv X Y) := by
  intro ι _ I J hIJ
  classical
  let I' : (Σ a : ι, words N (I a).length) → Word N := fun α => I α.1
  let K' : (Σ a : ι, words N (I a).length) → Word N := fun α => α.2.1
  let J' : (Σ a : ι, words N (I a).length) → Word N := fun α => J α.1
  have hX' := hX I' K' fun α => (mem_words.1 α.2.2).symm
  have hY' := hY K' J' fun α => (mem_words.1 α.2.2).trans (hIJ α.1)
  set H := (wordGram X I' K').hadamard (wordGram Y K' J')
  let B : Matrix (Σ a : ι, words N (I a).length) ι ℂ := Matrix.of fun α b => if α.1 = b then 1 else 0
  have hB : ∀ a b, (Bᴴ * H * B) a b =
      ∑ Kb : words N (I b).length, ∑ Ka : words N (I a).length, H ⟨a, Ka⟩ ⟨b, Kb⟩ := by
    intro a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply,
      Fintype.sum_sigma, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single b (by intro x hx; simp [hx])]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun Kb _ => ?_
    rw [Fintype.sum_eq_single a (by intro x hx; simp [hx])]
    simp only [ite_true]
  convert (hX'.hadamard hY').conjTranspose_mul_mul_same B using 1
  ext a b
  rw [hB, Finset.sum_comm]
  simp only [wordGram, General.kernelConv, H, Matrix.hadamard_apply, I', K', J', List.length_append,
    List.length_reverse]
  rw [sum_words_add, ← sum_words_reverse (I a).length, ← Finset.sum_coe_sort (words N (I a).length)]
  refine Finset.sum_congr rfl fun Ka _ => ?_
  rw [← Finset.sum_coe_sort (words N (I b).length)]

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (M : MagicUnitary N A)

theorem eval_monomial (I J : Word N) : M.eval (monomial I J) = M.coeff I J := by
  induction I generalizing J with
  | nil => cases J <;> simp [monomial, coeff]
  | cons i I ih =>
    cases J with
    | nil => simp [monomial, coeff]
    | cons j J =>
      rw [monomial, coeff, map_mul, ih]
      simp [eval]

def stateKernel (ψ : A →ₗ[ℂ] ℂ) : Kernel N := fun I J => ψ (M.coeff I J)

def powerKernel (ψ : A →ₗ[ℂ] ℂ) : ℕ → Kernel N
  | 0 => diagKernel
  | m + 1 => kernelConv (M.stateKernel ψ) (powerKernel ψ m)

theorem kernelFunctional_stateKernel (ψ : A →ₗ[ℂ] ℂ) :
    kernelFunctional (M.stateKernel ψ) = ψ ∘ₗ M.eval.toLinearMap :=
  linearMap_ext_monomial fun I J h => by
    simp [kernelFunctional_monomial _ h, stateKernel, eval_monomial]

theorem kernelFunctional_diagKernel :
    kernelFunctional (diagKernel (N := N)) = (perm 1).eval.toLinearMap :=
  linearMap_ext_monomial fun I J h => by
    rw [kernelFunctional_monomial _ h, AlgHom.toLinearMap_apply, eval_monomial, perm_coeff 1 h]
    simp [diagKernel, eq_comm]

noncomputable def transport (ψ : A →ₗ[ℂ] ℂ) : Poly N →ₗ[ℂ] Poly N :=
  (TensorProduct.lid ℂ (Poly N)).toLinearMap ∘ₗ
    TensorProduct.map (ψ ∘ₗ M.eval.toLinearMap) LinearMap.id ∘ₗ coproduct.toLinearMap

theorem eval_transport_eq_zero (hΔ : M.HasCoproduct) (ψ : A →ₗ[ℂ] ℂ) {f : Poly N}
    (hf : M.eval f = 0) : M.eval (M.transport ψ f) = 0 := by
  have key : M.eval.toLinearMap ∘ₗ (TensorProduct.lid ℂ (Poly N)).toLinearMap ∘ₗ
      TensorProduct.map (ψ ∘ₗ M.eval.toLinearMap) LinearMap.id =
      (TensorProduct.lid ℂ A).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id ∘ₗ
        (Algebra.TensorProduct.map M.eval M.eval).toLinearMap :=
    TensorProduct.ext' fun a b => by simp
  have := LinearMap.congr_fun key (coproduct f)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this
  simp only [transport, LinearMap.comp_apply, AlgHom.toLinearMap_apply, this, hΔ f hf, map_zero]

theorem kernelFunctional_conv_stateKernel (ψ : A →ₗ[ℂ] ℂ) (X : Kernel N) :
    kernelFunctional (kernelConv (M.stateKernel ψ) X) = kernelFunctional X ∘ₗ M.transport ψ :=
  linearMap_ext_monomial fun I J h => by
    rw [kernelFunctional_monomial _ h, LinearMap.comp_apply, transport]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, coproduct_monomial h, map_sum,
      TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
      LinearMap.id_coe, id_eq, smul_eq_mul]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [kernelFunctional_monomial _ (by rw [mem_words.1 hK]; exact h)]
    simp [stateKernel, eval_monomial]

theorem kernelFunctional_powerKernel_eq_zero (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (ψ : A →ₗ[ℂ] ℂ) (m : ℕ) {f : Poly N} (hf : M.eval f = 0) :
    kernelFunctional (M.powerKernel ψ m) f = 0 := by
  induction m generalizing f with
  | zero =>
    rw [powerKernel, kernelFunctional_diagKernel, AlgHom.toLinearMap_apply]
    exact hS f hf 1
  | succ m ih =>
    rw [powerKernel, kernelFunctional_conv_stateKernel, LinearMap.comp_apply]
    exact ih (M.eval_transport_eq_zero hΔ ψ hf)

theorem isPositiveKernel_stateKernel {ψ : A →ₗ[ℂ] ℂ} (hψ : ∀ a, 0 ≤ ψ (star a * a)) :
    IsPositiveKernel (M.stateKernel ψ) := by
  intro ι _ I J hIJ
  have hentry : ∀ x y, wordGram (M.stateKernel ψ) I J x y =
      ψ (star (M.coeff (I x) (J x)) * M.coeff (I y) (J y)) := fun x y => by
    simp only [wordGram, stateKernel]
    rw [M.coeff_append (by simp [hIJ x]), M.star_coeff (hIJ x)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext x y
    rw [Matrix.conjTranspose_apply, hentry, hentry, map_star_mul_comm hψ, star_star]
  · have : star c ⬝ᵥ (wordGram (M.stateKernel ψ) I J *ᵥ c) =
        ψ (star (∑ y, c y • M.coeff (I y) (J y)) * ∑ y, c y • M.coeff (I y) (J y)) := by
      simp only [dotProduct, Matrix.mulVec, hentry, star_sum, star_smul, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
        Pi.star_apply, RCLike.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [this]
    exact hψ _

theorem isPositiveKernel_powerKernel {ψ : A →ₗ[ℂ] ℂ} (hψ : ∀ a, 0 ≤ ψ (star a * a)) (m : ℕ) :
    IsPositiveKernel (M.powerKernel ψ m) := by
  induction m with
  | zero => exact isPositiveKernel_diagKernel
  | succ m ih => exact IsPositiveKernel.conv (M.isPositiveKernel_stateKernel hψ) ih

end MagicUnitary

end MaxQSub.General
