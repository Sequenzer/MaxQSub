import MaxQSub.General.Assembly
import MaxQSub.General.Seven
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MaxQSub.General

open scoped InnerProductSpace ComplexOrder

abbrev Edge := {p : Fin 7 × Fin 7 // p.1 < p.2}

namespace Edge

def Incident (e : Edge) (v : Fin 7) : Prop := e.1.1 = v ∨ e.1.2 = v

instance (e : Edge) (v : Fin 7) : Decidable (e.Incident v) := by unfold Incident; infer_instance

def image (e : Edge) (x : Fin 7) : Fin 7 :=
  if x = e.1.1 then e.1.2 else if x = e.1.2 then e.1.1 else x

def transposition (e : Edge) : Equiv.Perm (Fin 7) := Equiv.swap e.1.1 e.1.2

theorem transposition_apply (e : Edge) (x : Fin 7) : e.transposition x = e.image x :=
  Equiv.swap_apply_def _ _ _

end Edge

section Tables

def projected (e : Edge) (i j k : Fin 7) : ℤ :=
  if e.Incident i then
    if e.Incident j then
      if e.Incident k then (if i ≠ j ∧ i = k then -100 else 0) else (if i ≠ j then 20 else 0)
    else if i = k then 20 else if e.Incident k then 0 else if j ≠ k then -5 else 0
  else if e.Incident j then
    if e.Incident k then (if j ≠ k then 20 else 0) else if i = k then -428 else 102
  else if e.Incident k then (if i ≠ j then -5 else 0)
  else if i = k then (if i ≠ j then 214 else 0) else if i ≠ j ∧ j ≠ k then -68 else 0

def pairValue (e : Edge) (ab aB cc cd : ℤ) (p q : Fin 7) : ℤ :=
  if e.Incident p then (if e.Incident q then (if p = q then 0 else ab) else aB)
  else if e.Incident q then 0 else if p = q then cc else cd

def raiseSum {R : Type*} [Ring R] {n : ℕ} (r₀ r₁ r₂ r₃ r₄ : Fin n → Fin n → R) (i j k : Fin n) : R :=
  r₀ j k + (if i = j then r₁ i k else 0) + r₂ i k + (if j = k then r₃ i j else 0) + r₄ i j

def raised (e : Edge) : Fin 7 → Fin 7 → Fin 7 → ℤ :=
  raiseSum (pairValue e (-20) 428 525 593) (pairValue e (-812) 140 0 (-63))
    (pairValue e 832 (-568) 0 (-530)) (pairValue e (-952) 63 287 0) (pairValue e 120 (-20) 0 5)

def tripleValue (e : Edge) (i j k : Fin 7) : ℤ := if e.image i = k ∧ e.image j = j then 812 else 0

theorem tripleValue_eq : ∀ e i j k, tripleValue e i j k = projected e i j k + raised e i j k := by
  decide +kernel

theorem projected_killed : ∀ (e : Edge) (p q : Fin 7),
    ∑ a, projected e a p q = 0 ∧ projected e p p q = 0 ∧ ∑ a, projected e p a q = 0 ∧
      projected e p q q = 0 ∧ ∑ a, projected e p q a = 0 := by
  decide +kernel

def crossValue (e f : Edge) : ℤ :=
  ∑ i, ∑ j, if f.image j = j then projected e i j (f.image i) else 0

def agree (e f : Edge) : ℤ := ∑ i, if e.image i = f.image i then 1 else 0

def common (e f : Edge) : ℤ := ∑ v, if e.Incident v ∧ f.Incident v then 1 else 0

def edgeWeight (e f : Edge) : ℤ := 15 * (if e = f then 1 else 0) - 3 * common e f + 1

theorem edgeWeight_cross : ∑ e, ∑ f, edgeWeight e f * agree e f * crossValue e f = 3859800 := by
  decide +kernel

theorem edgeWeight_mul_edgeWeight : ∀ e f, ∑ g, edgeWeight e g * edgeWeight g f = 15 * edgeWeight e f := by
  decide +kernel

theorem edgeWeight_symm : ∀ e f, edgeWeight e f = edgeWeight f e := by
  decide +kernel

theorem incident_count : ∀ e : Edge, ∑ v, (if e.Incident v then 1 else 0 : ℤ) = 2 := by
  decide +kernel

theorem star_count : ∀ v i j : Fin 7, ∑ e : Edge, (if e.Incident v ∧ e.image j = i then 1 else 0 : ℤ) =
    5 * (if i = j then 1 else 0) - 7 * (if i = v ∧ j = v then 1 else 0) + (if i = v then 1 else 0) +
      (if j = v then 1 else 0) := by
  decide +kernel

theorem sum_mul_raiseSum_eq_zero {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → Fin n → Fin n → R)
    (h₀ : ∀ j k, ∑ a, f a j k = 0) (h₁ : ∀ i k, f i i k = 0) (h₂ : ∀ i k, ∑ a, f i a k = 0)
    (h₃ : ∀ i j, f i j j = 0) (h₄ : ∀ i j, ∑ a, f i j a = 0) (r₀ r₁ r₂ r₃ r₄ : Fin n → Fin n → R) :
    ∑ i, ∑ j, ∑ k, f i j k * raiseSum r₀ r₁ r₂ r₃ r₄ i j k = 0 := by
  have e₀ : ∑ i, ∑ j, ∑ k, f i j k * r₀ j k = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, h₀, zero_mul]
  have e₁ : ∑ i, ∑ j, ∑ k, f i j k * (if i = j then r₁ i k else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp [h₁]
  have e₂ : ∑ i, ∑ j, ∑ k, f i j k * r₂ i k = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, h₂, zero_mul]
  have e₃ : ∑ i, ∑ j, ∑ k, f i j k * (if j = k then r₃ i j else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [mul_ite, h₃]
  have e₄ : ∑ i, ∑ j, ∑ k, f i j k * r₄ i j = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_mul, h₄, zero_mul]
  simp only [raiseSum, mul_add, Finset.sum_add_distrib, e₀, e₁, e₂, e₃, e₄, add_zero]

theorem projected_gram (e f : Edge) :
    ∑ i, ∑ j, ∑ k, projected e i j k * projected f i j k = 812 * crossValue e f := by
  have hkill := projected_killed e
  have hzero := sum_mul_raiseSum_eq_zero (projected e) (fun j k => (hkill j k).1)
    (fun i k => (hkill i k).2.1) (fun i k => (hkill i k).2.2.1) (fun i j => (hkill i j).2.2.2.1)
    (fun i j => (hkill i j).2.2.2.2) (pairValue f (-20) 428 525 593)
    (pairValue f (-812) 140 0 (-63)) (pairValue f 832 (-568) 0 (-530))
    (pairValue f (-952) 63 287 0) (pairValue f 120 (-20) 0 5)
  have hsplit : ∀ i j k, projected f i j k = tripleValue f i j k - raised f i j k := fun i j k => by
    rw [tripleValue_eq]
    ring
  simp only [hsplit, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ i, ∑ j, ∑ k, projected e i j k * raised f i j k) = 0 from hzero, sub_zero, crossValue,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [tripleValue, ite_and, mul_ite, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_ite_eq]
    simp [mul_comm]
  · simp

end Tables

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary 7 A}

section Point

variable {σ : Equiv.Perm (Fin 7)} {φ : A →ₗ[ℂ] ℂ}

theorem point_mul (hφ : ∀ f, φ (M.eval f) = (perm σ).eval f) {a b : A} (ha : M.IsPolynomial a)
    (hb : M.IsPolynomial b) : φ (a * b) = φ a * φ b := by
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range M.eval).1 ha
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range M.eval).1 hb
  rw [← map_mul, hφ, hφ, hφ, map_mul]

theorem point_star_mul (hφ : ∀ f, φ (M.eval f) = (perm σ).eval f) {a b : A} (ha : M.IsPolynomial a)
    (hb : M.IsPolynomial b) : φ (star a * b) = star (φ a) * φ b := by
  obtain ⟨f, rfl⟩ := (AlgHom.mem_range M.eval).1 ha
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range M.eval).1 hb
  obtain ⟨f', hf, hf'⟩ := M.exists_star f
  rw [hf, ← map_mul, hφ, map_mul, ← hf' σ, hφ, hφ]

theorem point_u (hφ : ∀ f, φ (M.eval f) = (perm σ).eval f) (i j : Fin 7) :
    φ (M.u i j) = if σ j = i then 1 else 0 := by
  have h : M.u i j = M.eval (FreeAlgebra.ι ℂ (i, j)) := by simp [eval]
  rw [h, hφ]
  simp [eval, perm]

theorem point_sub_eq_zero (hφ : ∀ f, φ (M.eval f) = (perm (Equiv.swap i j)).eval f) (hij : i ≠ j) :
    φ (M.character - ((5 : ℝ) : ℂ) • 1) = 0 := by
  have h₁ : φ 1 = 1 := by simpa using hφ 1
  have h₂ : φ M.character = 5 := by
    rw [← eval_character, hφ, eval_character, character_swap hij]
    norm_num
  rw [map_sub, map_smul, h₁, h₂]
  norm_num

end Point

variable (M) (hS : M.ContainsSym)

noncomputable def edgePoint (e : Edge) : A →ₗ[ℂ] ℂ := (M.exists_point hS e.transposition).choose

theorem edgePoint_eval (e : Edge) (f : Poly 7) :
    M.edgePoint hS e (M.eval f) = (perm e.transposition).eval f :=
  (M.exists_point hS e.transposition).choose_spec f

theorem card_edge : Fintype.card Edge = 21 := by decide

noncomputable def averageState : M.SpectralState 5 where
  φ := (((21 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ e, M.edgePoint hS e
  one := by
    have h : ∀ e, M.edgePoint hS e 1 = 1 := fun e => by simpa using M.edgePoint_eval hS e 1
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, h, Finset.sum_const,
      Finset.card_univ, card_edge, smul_eq_mul]
    norm_num
  nonneg f := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    refine mul_nonneg (Complex.zero_le_real.2 (by norm_num)) (Finset.sum_nonneg fun e _ => ?_)
    rw [point_star_mul (M.edgePoint_eval hS e) (M.eval.mem_range_self f) (M.eval.mem_range_self f)]
    exact star_mul_self_nonneg _
  eigen := by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    have hpoly : M.IsPolynomial (M.character - ((5 : ℝ) : ℂ) • 1) :=
      M.isPolynomial_character.sub (M.isPolynomial_one.smul _)
    rw [Finset.sum_eq_zero, mul_zero]
    intro e _
    rw [point_star_mul (M.edgePoint_eval hS e) hpoly hpoly,
      point_sub_eq_zero (M.edgePoint_eval hS e) e.2.ne, mul_zero]

noncomputable def averageMap : A →ₗ[ℂ] EuclideanSpace ℂ Edge :=
  (EuclideanSpace.equiv Edge ℂ).symm.toLinearMap ∘ₗ
    LinearMap.pi fun e => (((√21)⁻¹ : ℝ) : ℂ) • M.edgePoint hS e

theorem averageMap_apply (a : A) (e : Edge) :
    M.averageMap hS a e = (((√21)⁻¹ : ℝ) : ℂ) * M.edgePoint hS e a := rfl

theorem isRepresentation_average : (M.averageState hS).IsRepresentation (M.averageMap hS) := by
  refine ⟨fun a b ha hb => ?_⟩
  rw [PiLp.inner_apply]
  simp only [averageMap_apply, RCLike.inner_apply, averageState, LinearMap.smul_apply,
    LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [point_star_mul (M.edgePoint_eval hS e) ha hb, map_mul, Complex.conj_ofReal]
  have h21 : ((√21)⁻¹ : ℝ) * (√21)⁻¹ = (21 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have : ((((√21)⁻¹ : ℝ) : ℂ)) * (((√21)⁻¹ : ℝ) : ℂ) = (((21 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h21]
  rw [Complex.star_def]
  linear_combination (starRingEnd ℂ (M.edgePoint hS e a) * M.edgePoint hS e b) * this

theorem averageMap_right_five (i j₁ j₂ j₃ l : Fin 7) (e : Edge) :
    M.averageMap hS (M.right [i, j₁, j₂, j₃, l]) e =
      (((√21)⁻¹ * ((if e.image i = l then (tripleValue e j₁ j₂ j₃ : ℝ) else 0) / 812) : ℝ) : ℂ) := by
  have hφ := M.edgePoint_eval hS e
  have hr : M.right [i, j₁, j₂, j₃, l] = M.u l i * (M.u j₃ j₁ * M.u j₂ j₂) := by
    rw [show [i, j₁, j₂, j₃, l] = i :: ([j₁, j₂, j₃] ++ [l]) from rfl, right_ends,
      show [j₁, j₂, j₃] = j₁ :: ([j₂] ++ [j₃]) from rfl, right_ends, right_singleton]
  rw [averageMap_apply, hr, point_mul hφ (M.isPolynomial_u _ _)
    ((M.isPolynomial_u _ _).mul (M.isPolynomial_u _ _)), point_mul hφ (M.isPolynomial_u _ _)
    (M.isPolynomial_u _ _), point_u hφ, point_u hφ, point_u hφ]
  simp only [Edge.transposition_apply, tripleValue]
  split_ifs <;> simp_all

theorem averageMap_right_two (i j : Fin 7) (e : Edge) :
    M.averageMap hS (M.right [j, i]) e = (((√21)⁻¹ : ℝ) : ℂ) * (if e.image j = i then 1 else 0) := by
  have hr : M.right [j, i] = M.u i j := by
    rw [show [j, i] = j :: ([] ++ [i]) from rfl, right_ends, right_nil, mul_one]
  rw [averageMap_apply, hr, point_u (M.edgePoint_eval hS e), Edge.transposition_apply]

end MagicUnitary

noncomputable def vertexSum (v : Fin 7) : EuclideanSpace ℂ Edge →ₗ[ℂ] ℂ :=
  ∑ e, (if e.Incident v then (1 : ℂ) else 0) • EuclideanSpace.projₗ e

theorem vertexSum_apply (v : Fin 7) (h : EuclideanSpace ℂ Edge) :
    vertexSum v h = ∑ e, if e.Incident v then h e else 0 := by
  rw [vertexSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def vertexFree : Submodule ℂ (EuclideanSpace ℂ Edge) where
  carrier := {h | ∀ v, vertexSum v h = 0}
  add_mem' ha hb v := by rw [map_add, ha v, hb v, add_zero]
  zero_mem' v := map_zero _
  smul_mem' c h hh v := by rw [map_smul, hh v, smul_zero]

theorem raised_cast (e : Edge) (i j k : Fin 7) : ((raised e i j k : ℤ) : ℂ) =
    raiseSum (fun p q => (pairValue e (-20) 428 525 593 p q : ℂ))
      (fun p q => (pairValue e (-812) 140 0 (-63) p q : ℂ)) (fun p q => (pairValue e 832 (-568) 0 (-530) p q : ℂ))
      (fun p q => (pairValue e (-952) 63 287 0 p q : ℂ)) (fun p q => (pairValue e 120 (-20) 0 5 p q : ℂ)) i j k := by
  unfold raised raiseSum
  push_cast
  rfl

noncomputable def edgeAverage (h : EuclideanSpace ℂ Edge) : EuclideanSpace ℂ Edge :=
  WithLp.toLp 2 fun e => ∑ f, ((edgeWeight e f : ℂ) / 15) * h f

theorem sum_eq_zero_of_mem_vertexFree {s : EuclideanSpace ℂ Edge} (hs : s ∈ vertexFree) :
    ∑ e, s e = 0 := by
  have h : ∑ v, vertexSum v s = 2 * ∑ e, s e := by
    simp only [vertexSum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hc : ∑ v, (if e.Incident v then (1 : ℂ) else 0) = 2 := by exact_mod_cast incident_count e
    rw [← hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have h0 : ∑ v, vertexSum v s = 0 := Finset.sum_eq_zero fun v _ => hs v
  rw [h0] at h
  exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero

theorem inner_edgeAverage {s : EuclideanSpace ℂ Edge} (hs : s ∈ vertexFree) (h : EuclideanSpace ℂ Edge) :
    ⟪s, edgeAverage h⟫_ℂ = ⟪s, h⟫_ℂ := by
  have hcol : ∀ f, ∑ e, starRingEnd ℂ (s e) * ((edgeWeight e f : ℂ) / 15) = starRingEnd ℂ (s f) := by
    intro f
    have hcommon : ∑ e, starRingEnd ℂ (s e) * (common e f : ℂ) = 0 := by
      simp only [common, Int.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hf : f.Incident v
      · have := congrArg (starRingEnd ℂ) (hs v)
        rw [vertexSum_apply, map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e.Incident v <;> simp [he, hf]
      · exact Finset.sum_eq_zero fun e _ => by simp [hf]
    have hall : ∑ e, starRingEnd ℂ (s e) = 0 := by
      rw [← map_sum, sum_eq_zero_of_mem_vertexFree hs, map_zero]
    have hsplit : ∀ e, starRingEnd ℂ (s e) * ((edgeWeight e f : ℂ) / 15) =
        (if e = f then starRingEnd ℂ (s e) else 0) - starRingEnd ℂ (s e) * (common e f : ℂ) / 5 +
          starRingEnd ℂ (s e) / 15 := by
      intro e
      simp only [edgeWeight]
      push_cast
      split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_div, hcommon, hall]
    ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, edgeAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← hcol f, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem edgeWeight_cast_mul (e f : Edge) :
    ∑ g, (edgeWeight g e : ℝ) / 15 * ((edgeWeight g f : ℝ) / 15) = (edgeWeight e f : ℝ) / 15 := by
  have h : ∑ g, (edgeWeight e g : ℝ) * edgeWeight g f = 15 * edgeWeight e f := by
    exact_mod_cast edgeWeight_mul_edgeWeight e f
  rw [show (edgeWeight e f : ℝ) / 15 = (∑ g, (edgeWeight e g : ℝ) * edgeWeight g f) / 225 by
    rw [h]; ring, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show (edgeWeight g e : ℝ) = edgeWeight e g by exact_mod_cast edgeWeight_symm g e]
  ring

theorem sum_sq_edgeAverage (g : Edge → ℝ) :
    ∑ e, (∑ f, (edgeWeight e f : ℝ) / 15 * g f) ^ 2 =
      ∑ f, ∑ f', (edgeWeight f f' : ℝ) / 15 * (g f * g f') := by
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [← edgeWeight_cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e _ => by ring

noncomputable def projectedValue : Word 7 → Edge → ℝ
  | [i, j₁, j₂, j₃, l], e => (√21)⁻¹ * ((if e.image i = l then (projected e j₁ j₂ j₃ : ℝ) else 0) / 812)
  | _, _ => 0

noncomputable def raisedValue : Word 7 → Edge → ℝ
  | [i, j₁, j₂, j₃, l], e => (√21)⁻¹ * ((if e.image i = l then (raised e j₁ j₂ j₃ : ℝ) else 0) / 812)
  | _, _ => 0

noncomputable def edgeVector (g : Edge → ℝ) : EuclideanSpace ℂ Edge := WithLp.toLp 2 fun e => (g e : ℂ)

theorem sum_projectedValue_mul (f f' : Edge) :
    ∑ K ∈ words 7 5, projectedValue K f * projectedValue K f' =
      (agree f f' * crossValue f f' : ℝ) / (812 * 21) := by
  have hg : ∀ i j₁ j₂ j₃, ∑ l, projectedValue [i, j₁, j₂, j₃, l] f * projectedValue [i, j₁, j₂, j₃, l] f' =
      (if f.image i = f'.image i then 1 else 0) * (projected f j₁ j₂ j₃ * projected f' j₁ j₂ j₃ : ℝ) /
        (812 ^ 2 * 21) := by
    intro i j₁ j₂ j₃
    have h21 : (√21)⁻¹ * (√21)⁻¹ = (21 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp only [projectedValue]
    rw [Finset.sum_eq_single (f.image i)]
    · by_cases h : f'.image i = f.image i
      · simp only [h, ↓reduceIte]
        linear_combination (projected f j₁ j₂ j₃ * projected f' j₁ j₂ j₃ : ℝ) / 812 ^ 2 * h21
      · simp only [h, Ne.symm h, ↓reduceIte]
        ring
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have hgram : ∑ j₁, ∑ j₂, ∑ j₃, (projected f j₁ j₂ j₃ * projected f' j₁ j₂ j₃ : ℝ) =
      812 * crossValue f f' := by exact_mod_cast projected_gram f f'
  have hswap : ∀ F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ,
      ∑ l, ∑ a, ∑ b, ∑ c, F l a b c = ∑ a, ∑ b, ∑ c, ∑ l, F l a b c := by
    intro F
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hi : ∀ i, ∑ l, ∑ j₁, ∑ j₂, ∑ j₃,
      projectedValue [i, j₁, j₂, j₃, l] f * projectedValue [i, j₁, j₂, j₃, l] f' =
        (if f.image i = f'.image i then 1 else 0) * (812 * crossValue f f') / (812 ^ 2 * 21) := by
    intro i
    rw [hswap fun l j₁ j₂ j₃ => projectedValue [i, j₁, j₂, j₃, l] f * projectedValue [i, j₁, j₂, j₃, l] f']
    simp only [hg, ← Finset.sum_div, ← Finset.mul_sum, hgram]
  rw [show (5 : ℕ) = 3 + 2 from rfl, sum_words_ends]
  simp only [sum_words_three, List.cons_append, List.nil_append]
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_div, ← Finset.sum_mul]
  simp only [agree]
  push_cast
  field_simp

theorem mass_edgeAverage :
    mass 5 (fun K => edgeAverage (edgeVector (projectedValue K))) = 9190 / 609 := by
  have hK : ∀ K, ‖edgeAverage (edgeVector (projectedValue K))‖ ^ 2 =
      ∑ f, ∑ f', (edgeWeight f f' : ℝ) / 15 * (projectedValue K f * projectedValue K f') := by
    intro K
    rw [EuclideanSpace.norm_sq_eq, ← sum_sq_edgeAverage]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [show edgeAverage (edgeVector (projectedValue K)) e =
        ((∑ f, (edgeWeight e f : ℝ) / 15 * projectedValue K f : ℝ) : ℂ) by
      simp [edgeAverage, edgeVector], Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc : ∑ f, ∑ f', (edgeWeight f f' * agree f f' * crossValue f f' : ℝ) = 3859800 := by
    exact_mod_cast edgeWeight_cross
  rw [mass, Finset.sum_congr rfl fun K _ => hK K, Finset.sum_comm]
  calc ∑ f, ∑ K ∈ words 7 5, ∑ f', (edgeWeight f f' : ℝ) / 15 * (projectedValue K f * projectedValue K f')
      = ∑ f, ∑ f', (edgeWeight f f' * agree f f' * crossValue f f' : ℝ) / (15 * 812 * 21) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f' _ => ?_
        rw [← Finset.mul_sum, sum_projectedValue_mul]
        ring
    _ = 9190 / 609 := by
        simp only [← Finset.sum_div, hc]
        norm_num

theorem sum_conj_apply_eq_zero {ι : Type*} [Fintype ι] {v : ι → EuclideanSpace ℂ Edge}
    (h : ∑ a, v a = 0) (e : Edge) : ∑ a, starRingEnd ℂ (v a e) = 0 := by
  have := congrArg (fun w : EuclideanSpace ℂ Edge => starRingEnd ℂ (w e)) h
  simpa [WithLp.ofLp_sum, map_sum] using this

theorem conj_apply_eq_zero {v : EuclideanSpace ℂ Edge} (h : v = 0) (e : Edge) :
    starRingEnd ℂ (v e) = 0 := by
  simp [h]

theorem dot_raisedValue_eq_zero {c : Word 7 → EuclideanSpace ℂ Edge} (hc : IsKilled 9 5 c) :
    dot 5 c (fun K => edgeVector (raisedValue K)) = 0 := by
  simp only [dot, PiLp.inner_apply, RCLike.inner_apply, edgeVector]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [show (5 : ℕ) = 3 + 2 from rfl, sum_words_ends]
  simp only [sum_words_three, List.cons_append, List.nil_append]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  have hlow : ∀ t, 2 ≤ t → t ≤ 6 → ∀ j k, lower t c [i, j, k, l] = 0 := fun t ht ht' j k =>
    hc t (by omega) [i, j, k, l] rfl
  have key := sum_mul_raiseSum_eq_zero (fun j₁ j₂ j₃ => starRingEnd ℂ (c [i, j₁, j₂, j₃, l] e))
    (fun j k => sum_conj_apply_eq_zero (by simpa [lower, cap] using hlow 2 le_rfl (by norm_num) j k) e)
    (fun j k => conj_apply_eq_zero (by simpa [lower, merge] using hlow 3 (by norm_num) (by norm_num) j k) e)
    (fun j k => sum_conj_apply_eq_zero (by simpa [lower, cap] using hlow 4 (by norm_num) (by norm_num) j k) e)
    (fun j k => conj_apply_eq_zero (by simpa [lower, merge] using hlow 5 (by norm_num) (by norm_num) j k) e)
    (fun j k => sum_conj_apply_eq_zero (by simpa [lower, cap] using hlow 6 (by norm_num) le_rfl j k) e)
    (fun p q => (pairValue e (-20) 428 525 593 p q : ℂ)) (fun p q => (pairValue e (-812) 140 0 (-63) p q : ℂ))
    (fun p q => (pairValue e 832 (-568) 0 (-530) p q : ℂ)) (fun p q => (pairValue e (-952) 63 287 0 p q : ℂ))
    (fun p q => (pairValue e 120 (-20) 0 5 p q : ℂ))
  simp only [← raised_cast] at key
  by_cases h : e.image i = l
  · simp only [raisedValue, h, ↓reduceIte]
    refine (Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl
      fun j₃ _ => (?_ : _ = (((√21)⁻¹ / 812 : ℝ) : ℂ) *
        (starRingEnd ℂ (c [i, j₁, j₂, j₃, l] e) * (raised e j₁ j₂ j₃ : ℂ)))).trans ?_
    · push_cast
      ring
    · simp only [← Finset.mul_sum, key, mul_zero]
  · simp [raisedValue, h]

theorem dot_edgeVector_eq {c : Word 7 → EuclideanSpace ℂ Edge}
    (hS' : ∀ K, K.length = 5 → c K ∈ vertexFree) (g : Word 7 → Edge → ℝ) :
    dot 5 c (fun K => edgeVector (g K)) = dot 5 c (fun K => edgeAverage (edgeVector (g K))) :=
  Finset.sum_congr rfl fun K hK => (inner_edgeAverage (hS' K (mem_words.1 hK)) _).symm

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (M : MagicUnitary 7 A) (hS : M.ContainsSym)

theorem project_mem_vertexFree {L : Word 7} (hL : L.length = 2) :
    project 2 (fun I => M.averageMap hS (M.right I.reverse)) L ∈ vertexFree := by
  intro v
  set c : ℂ := (((√21)⁻¹ : ℝ) : ℂ)
  let r : ℕ → Word 7 → ℂ := fun t I => match I with
    | [x] => if t = 1 then c * (5 - 7 * if x = v then 1 else 0) else c * if x = v then 1 else 0
    | _ => 0
  rw [map_project]
  refine project_eq_zero_of_raise (s := 1) (by norm_num) r (fun I hI => ?_) hL
  obtain ⟨i, j, rfl⟩ : ∃ i j, I = [i, j] := by
    match I, hI with
    | [i, j], _ => exact ⟨i, j, rfl⟩
  have hcount := star_count v i j
  have hcount' : ∑ e : Edge, (if e.Incident v ∧ e.image j = i then (1 : ℂ) else 0) =
      5 * (if i = j then 1 else 0) - 7 * (if i = v ∧ j = v then 1 else 0) +
        (if i = v then 1 else 0) + (if j = v then 1 else 0) := by
    exact_mod_cast hcount
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    averageMap_right_two, vertexSum_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [raise, r]
  have hsum : ∑ e : Edge, (if e.Incident v then c * (if e.image j = i then 1 else 0) else 0) =
      c * ∑ e : Edge, (if e.Incident v ∧ e.image j = i then (1 : ℂ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all
  rw [hsum, hcount']
  norm_num
  split_ifs <;> simp_all
  ring

theorem averageMap_right_eq {K : Word 7} (hK : K.length = 5) :
    M.averageMap hS (M.right K) = edgeVector (projectedValue K) + edgeVector (raisedValue K) := by
  match K, hK with
  | [i, j₁, j₂, j₃, l], _ =>
    ext e
    rw [PiLp.add_apply, averageMap_right_five]
    simp only [edgeVector, projectedValue, raisedValue, tripleValue_eq, PiLp.toLp_apply]
    split_ifs <;> push_cast <;> ring

theorem norm_dot_sq_le {c : Word 7 → EuclideanSpace ℂ Edge} (hc : IsKilled 9 5 c)
    (hcS : ∀ K, K.length = 5 → c K ∈ vertexFree) :
    ‖dot 5 c (fun K => M.averageMap hS (M.right K))‖ ^ 2 ≤ mass 5 c * (9190 / 609) := by
  have hdot : dot 5 c (fun K => M.averageMap hS (M.right K)) =
      dot 5 c (fun K => edgeAverage (edgeVector (projectedValue K))) := by
    rw [dot_congr (b' := (fun K => edgeVector (projectedValue K)) + fun K => edgeVector (raisedValue K))
      (fun _ _ => rfl) fun K hK => M.averageMap_right_eq hS hK, dot_add_right,
      dot_raisedValue_eq_zero hc, add_zero, dot_edgeVector_eq hcS]
  rw [hdot, ← mass_edgeAverage]
  exact norm_dot_le 5 c _

end MagicUnitary

end MaxQSub.General
