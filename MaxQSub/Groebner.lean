import MaxQSub.Main
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Infix
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

namespace MaxQSub

noncomputable section

open Finset

abbrev U (i j : Fin 6) : Poly := FreeAlgebra.ι ℂ (i, j)

def rs (i : Fin 6) : Poly := ∑ j, U i j - 1
def cs (j : Fin 6) : Poly := ∑ i, U i j - 1
def ip (i j : Fin 6) : Poly := U i j * U i j - U i j
def wel (i j k : Fin 6) : Poly := U i j * U i k
def inj (i j k : Fin 6) : Poly := U i j * U k j

inductive IsRelation : Poly → Prop
  | rs (i) : IsRelation (rs i)
  | cs (j) : IsRelation (cs j)
  | ip (i j) : IsRelation (ip i j)
  | wel (i) {j k} : j ≠ k → IsRelation (wel i j k)
  | inj {i k} (j) : i ≠ k → IsRelation (inj i j k)

def I6 : TwoSidedIdeal Poly := .span {f | IsRelation f}

theorem mem_I6 {f : Poly} (h : IsRelation f) : f ∈ I6 := TwoSidedIdeal.subset_span h

abbrev Word := FreeMonoid (Fin 6 × Fin 6)

def letterKey (x : Fin 6 × Fin 6) : (Fin 6)ᵒᵈ ×ₗ (Fin 6)ᵒᵈ :=
  toLex (OrderDual.toDual x.2, OrderDual.toDual x.1)

def wordKey (w : Word) : ℕ ×ₗ List ((Fin 6)ᵒᵈ ×ₗ (Fin 6)ᵒᵈ) :=
  toLex (w.toList.length, w.toList.map letterKey)

theorem letterKey_injective : Function.Injective letterKey := by
  intro x y h
  simp only [letterKey, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at h
  exact Prod.ext h.2 h.1

theorem wordKey_injective : Function.Injective wordKey := by
  intro v w h
  simp only [wordKey, toLex_inj, Prod.mk.injEq] at h
  exact FreeMonoid.toListEquiv.injective ((List.map_injective_iff.2 letterKey_injective) h.2)

instance deglex : LinearOrder Word := LinearOrder.lift' wordKey wordKey_injective

def lm (f : Poly) : Word :=
  let s := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  if h : s.Nonempty then s.max' h else 1

def Divides (v w : Word) : Prop := v.toList <:+: w.toList

def IsGroebnerBasis (I : TwoSidedIdeal Poly) (G : Set Poly) : Prop :=
  (∀ g ∈ G, g ∈ I) ∧ ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ Divides (lm g) (lm f)

def act (σ τ : Equiv.Perm (Fin 6)) : Poly →ₐ[ℂ] Poly :=
  FreeAlgebra.lift ℂ fun x => U (σ x.1) (τ x.2)

def actWord (σ τ : Equiv.Perm (Fin 6)) : Word →* Word := FreeMonoid.map fun x => (σ x.1, τ x.2)

def ordOrbit (f : Poly) : Set Poly :=
  {g | ∃ σ τ, g = act σ τ f ∧ lm g = actWord σ τ (lm f)}

def rinj (k j : Fin 6) : Poly :=
  ∑ a ∈ Ici 2, U k 1 * U j a - ∑ a ∈ Ici 2, U k a * U j 0 + U j 0 - U k 1

def rwel (k j : Fin 6) : Poly :=
  ∑ a ∈ Ici 2, U 1 k * U a j - ∑ a ∈ Ici 2, U a k * U 0 j + U 0 j - U 1 k

def bg2 (i : Fin 6) : Poly := U 5 1 * inj 4 2 i - rinj 5 4 * U i 2

def bg8 (i : Fin 6) : Poly := U 1 5 * wel 2 4 i - rwel 5 4 * U 2 i

def reps : Fin 11 → Poly :=
  ![cs 5, rs 5, ip 5 5, wel 5 5 4, inj 5 5 4, rwel 5 4, rinj 5 4, bg2 3, bg2 5, bg8 3, bg8 5]

def G6 : Set Poly := ⋃ i, ordOrbit (reps i)

@[simp] theorem act_U (σ τ : Equiv.Perm (Fin 6)) (i j : Fin 6) :
    act σ τ (U i j) = U (σ i) (τ j) :=
  FreeAlgebra.lift_ι_apply _ _

theorem act_relation (σ τ : Equiv.Perm (Fin 6)) {f : Poly} (h : IsRelation f) :
    IsRelation (act σ τ f) := by
  cases h with
  | rs i =>
    have : act σ τ (rs i) = rs (σ i) := by
      simp [rs, map_sum, Equiv.sum_comp τ (fun j => U (σ i) j)]
    exact this ▸ .rs _
  | cs j =>
    have : act σ τ (cs j) = cs (τ j) := by
      simp [cs, map_sum, Equiv.sum_comp σ (fun i => U i (τ j))]
    exact this ▸ .cs _
  | ip i j => simpa [ip] using IsRelation.ip (σ i) (τ j)
  | wel i h => simpa [wel] using IsRelation.wel (σ i) (τ.injective.ne h)
  | inj j h => simpa [inj] using IsRelation.inj (τ j) (σ.injective.ne h)

theorem act_mem_I6 (σ τ : Equiv.Perm (Fin 6)) {f : Poly} (hf : f ∈ I6) : act σ τ f ∈ I6 := by
  have : I6 ≤ I6.comap (act σ τ) :=
    TwoSidedIdeal.span_le.2 fun f h => (TwoSidedIdeal.mem_comap _).2 (mem_I6 (act_relation σ τ h))
  exact (TwoSidedIdeal.mem_comap _).1 (this hf)

theorem sum_Ici_two (f : Fin 6 → Poly) : ∑ a ∈ Ici 2, f a = ∑ a, f a - f 0 - f 1 := by
  rw [show Ici (2 : Fin 6) = {2, 3, 4, 5} from by decide, Fin.sum_univ_six]
  simp
  abel

theorem rinj_eq (k j : Fin 6) :
    rinj k j = U k 1 * rs j - rs k * U j 0 - inj k 1 j + inj k 0 j := by
  simp only [rinj, rs, inj, sum_Ici_two, mul_sum, sum_mul, mul_sub, sub_mul, mul_one, one_mul]
  abel

theorem rwel_eq (k j : Fin 6) :
    rwel k j = U 1 k * cs j - cs k * U 0 j - wel 1 k j + wel 0 k j := by
  simp only [rwel, cs, wel, sum_Ici_two, mul_sum, sum_mul, mul_sub, sub_mul, mul_one, one_mul]
  abel

theorem rinj_mem_I6 {k j : Fin 6} (h : k ≠ j) : rinj k j ∈ I6 := by
  rw [rinj_eq]
  exact add_mem (sub_mem (sub_mem (I6.mul_mem_left _ _ (mem_I6 (.rs j)))
    (I6.mul_mem_right _ _ (mem_I6 (.rs k)))) (mem_I6 (.inj 1 h))) (mem_I6 (.inj 0 h))

theorem rwel_mem_I6 {k j : Fin 6} (h : k ≠ j) : rwel k j ∈ I6 := by
  rw [rwel_eq]
  exact add_mem (sub_mem (sub_mem (I6.mul_mem_left _ _ (mem_I6 (.cs j)))
    (I6.mul_mem_right _ _ (mem_I6 (.cs k)))) (mem_I6 (.wel 1 h))) (mem_I6 (.wel 0 h))

theorem bg2_mem_I6 {i : Fin 6} (h : 4 ≠ i) : bg2 i ∈ I6 :=
  sub_mem (I6.mul_mem_left _ _ (mem_I6 (.inj 2 h))) (I6.mul_mem_right _ _ (rinj_mem_I6 (by decide)))

theorem bg8_mem_I6 {i : Fin 6} (h : 4 ≠ i) : bg8 i ∈ I6 :=
  sub_mem (I6.mul_mem_left _ _ (mem_I6 (.wel 2 h))) (I6.mul_mem_right _ _ (rwel_mem_I6 (by decide)))

theorem reps_mem_I6 (i : Fin 11) : reps i ∈ I6 := by
  fin_cases i
  · exact mem_I6 (.cs 5)
  · exact mem_I6 (.rs 5)
  · exact mem_I6 (.ip 5 5)
  · exact mem_I6 (.wel 5 (by decide))
  · exact mem_I6 (.inj 5 (by decide))
  · exact rwel_mem_I6 (by decide)
  · exact rinj_mem_I6 (by decide)
  · exact bg2_mem_I6 (by decide)
  · exact bg2_mem_I6 (by decide)
  · exact bg8_mem_I6 (by decide)
  · exact bg8_mem_I6 (by decide)

theorem G6_subset_I6 : ∀ g ∈ G6, g ∈ I6 := by
  intro g hg
  obtain ⟨_, ⟨i, rfl⟩, σ, τ, rfl, -⟩ := hg
  exact act_mem_I6 σ τ (reps_mem_I6 i)

theorem leading_divisible : ∀ f ∈ I6, f ≠ 0 → ∃ g ∈ G6, g ≠ 0 ∧ Divides (lm g) (lm f) := by
  sorry

theorem finite_gb : IsGroebnerBasis I6 G6 := ⟨G6_subset_I6, leading_divisible⟩

theorem MagicUnitary.eval_eq_zero_of_mem_I6 {B : Type*} [CStarAlgebra B] (M : MagicUnitary B)
    {f : Poly} (hf : f ∈ I6) : M.eval f = 0 := by
  have hU : ∀ i j, M.eval (U i j) = M.u i j := fun i j => FreeAlgebra.lift_ι_apply _ _
  have : I6 ≤ TwoSidedIdeal.ker M.eval := by
    refine TwoSidedIdeal.span_le.2 fun f h => (TwoSidedIdeal.mem_ker _).2 ?_
    cases h with
    | rs i => simp [rs, map_sum, hU, M.row]
    | cs j => simp [cs, map_sum, hU, M.col]
    | ip i j => simp [ip, hU, M.idem]
    | wel i h => simp [wel, hU, M.row_orth i h]
    | inj j h => simp [inj, hU, M.col_orth j h]
  exact (TwoSidedIdeal.mem_ker _).1 (this hf)

end

end MaxQSub
