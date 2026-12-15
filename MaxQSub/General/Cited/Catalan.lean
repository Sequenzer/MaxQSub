import MaxQSub.General.Difference
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection

namespace MaxQSub.General

open Matrix Module
open scoped ComplexOrder

variable {N : ℕ}

section Coordinates

variable (N) in
abbrev LetterVec (r : ℕ) := (Fin r → Fin N) → ℂ

variable {r : ℕ}

def extendLinear (r : ℕ) : LetterVec N r →ₗ[ℂ] Word N → ℂ where
  toFun := extend
  map_add' u v := by ext I; by_cases h : I.length = r <;> simp [extend, h]
  map_smul' c u := by ext I; by_cases h : I.length = r <;> simp [extend, h]

def restrictLinear (r : ℕ) : (Word N → ℂ) →ₗ[ℂ] LetterVec N r where
  toFun f g := f (List.ofFn g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extend_eq_zero (u : LetterVec N r) {I : Word N} (hI : I.length ≠ r) : extend u I = 0 := by
  simp [extend, hI]

theorem extend_restrict (f : Word N → ℂ) {I : Word N} (hI : I.length = r) :
    extend (restrictLinear r f) I = f I := by
  subst hI
  simp [extend, restrictLinear]

theorem extendLinear_injective : Function.Injective (extendLinear (N := N) r) :=
  fun u v h => funext fun g => by
    rw [← extend_ofFn u g, ← extend_ofFn v g]
    exact congrFun h _

theorem extend_star (u : LetterVec N r) (I : Word N) : extend (star u) I = star (extend u I) := by
  unfold extend
  split_ifs <;> simp

theorem dotProduct_eq_pair (u v : LetterVec N r) : u ⬝ᵥ v = pair r (extend u) (extend v) := by
  simp [pair, sum_words_eq_sum_ofFn, dotProduct]

def lowerVec (r i : ℕ) : LetterVec N (r + 1) →ₗ[ℂ] LetterVec N r :=
  restrictLinear r ∘ₗ lowerL i ∘ₗ extendLinear (r + 1)

def raiseVec (r i : ℕ) : LetterVec N r →ₗ[ℂ] LetterVec N (r + 1) :=
  restrictLinear (r + 1) ∘ₗ raiseL i ∘ₗ extendLinear r

theorem lowerVec_apply (i : ℕ) (u : LetterVec N (r + 1)) (g : Fin r → Fin N) :
    lowerVec r i u g = lower i (extend u) (List.ofFn g) := by
  simp [lowerVec, restrictLinear, extendLinear, lowerL_apply]

theorem extend_lowerVec (i : ℕ) (u : LetterVec N (r + 1)) {I : Word N} (hI : I.length = r) :
    extend (lowerVec r i u) I = lower i (extend u) I := by
  rw [lowerVec, LinearMap.comp_apply, extend_restrict _ hI]
  simp [extendLinear, lowerL_apply]

theorem extend_raiseVec (i : ℕ) (w : LetterVec N r) {I : Word N} (hI : I.length = r + 1) :
    extend (raiseVec r i w) I = raise i (extend w) I := by
  rw [raiseVec, LinearMap.comp_apply, extend_restrict _ hI]
  simp [extendLinear, raiseL_apply]

theorem dotProduct_raiseVec {i : ℕ} (hi : i < 2 * r + 1) (u : LetterVec N (r + 1))
    (w : LetterVec N r) : u ⬝ᵥ raiseVec r i w = lowerVec r i u ⬝ᵥ w := by
  rw [dotProduct_eq_pair, dotProduct_eq_pair,
    pair_congr (fun _ _ => rfl) fun I hI => extend_raiseVec i w hI, pair_comm, pair_raise hi,
    pair_comm]
  exact pair_congr (fun I hI => (extend_lowerVec i u hI).symm) fun _ _ => rfl

theorem lower_extend_eq_zero {u : LetterVec N r} {i : ℕ} (hi : i < 2 * r - 1)
    (hu : generator N r i *ᵥ u = 0) : ∀ I, I.length + 1 = r → lower i (extend u) I = 0 :=
  (lower_eq_zero_iff hi (extend u)).2 (by simpa using hu)

theorem generator_mulVec_eq {i : ℕ} (hi : i < 2 * r + 1) (u : LetterVec N (r + 1)) :
    generator N (r + 1) i *ᵥ u = raiseVec r i (lowerVec r i u) := by
  funext g
  have := generator_mulVec (r := r + 1) (i := i) (by omega) (extend u) g
  simp only [extend_ofFn] at this
  rw [this]
  change _ = raiseL i (extend (lowerVec r i u)) (List.ofFn g)
  rw [raiseL_apply, raise_congr i (fun J hJ => extend_lowerVec i u hJ) (by simp)]

end Coordinates

section Noncrossing

variable {r : ℕ}

def noncrossingVec (r : ℕ) : Submodule ℂ (LetterVec N r) :=
  (noncrossingSpace N r).comap (extendLinear r)

theorem mem_noncrossingVec {u : LetterVec N r} :
    u ∈ noncrossingVec r ↔ IsNoncrossing r (extend u) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hI => extend_eq_zero u hI⟩⟩

theorem lowerVec_mem {i : ℕ} (hi : i < 2 * r + 1) {u : LetterVec N (r + 1)}
    (hu : u ∈ noncrossingVec (r + 1)) : lowerVec r i u ∈ noncrossingVec r :=
  mem_noncrossingVec.2 (((mem_noncrossingVec.1 hu).lower hi).congr fun _ hI =>
    extend_lowerVec i u hI)

theorem raiseVec_mem {i : ℕ} (hi : i < 2 * r + 1) {w : LetterVec N r}
    (hw : w ∈ noncrossingVec r) : raiseVec r i w ∈ noncrossingVec (r + 1) :=
  mem_noncrossingVec.2 (((mem_noncrossingVec.1 hw).raise hi).congr fun _ hI =>
    extend_raiseVec i w hI)

theorem star_mem_noncrossingVec {u : LetterVec N r} (hu : u ∈ noncrossingVec r) :
    star u ∈ noncrossingVec r :=
  mem_noncrossingVec.2 ((mem_noncrossingVec.1 hu).conj.congr fun I _ => extend_star u I)

theorem generator_mulVec_mem (i : ℕ) {u : LetterVec N r} (hu : u ∈ noncrossingVec r) :
    generator N r i *ᵥ u ∈ noncrossingVec r := by
  obtain _ | s := r
  · simp [generator]
  · by_cases hi : i < 2 * s + 1
    · rw [generator_mulVec_eq hi]
      exact raiseVec_mem hi (lowerVec_mem hi hu)
    · have : generator N (s + 1) i = 0 := by simp [generator]; omega
      simp [this]

theorem partialProjection_mulVec_mem (n : ℕ) {u : LetterVec N r} (hu : u ∈ noncrossingVec r) :
    partialProjection N r n *ᵥ u ∈ noncrossingVec r := by
  induction n generalizing u with
  | zero => simpa [partialProjection, jonesWenzl] using hu
  | succ n ih =>
    rw [partialProjection, jonesWenzl, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec]
    exact sub_mem (ih hu)
      (Submodule.smul_of_tower_mem _ _ (ih (generator_mulVec_mem n (ih hu))))

theorem transpose_partialProjection (n : ℕ) :
    (partialProjection N r n)ᵀ = partialProjection N r n := by
  induction n with
  | zero => simp [partialProjection, jonesWenzl]
  | succ n ih =>
    simp only [partialProjection, jonesWenzl] at ih ⊢
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_mul, ih, transpose_generator,
      mul_assoc]

theorem partialProjection_mulVec_dotProduct (n : ℕ) (u v : LetterVec N r) :
    (partialProjection N r n *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (partialProjection N r n *ᵥ v) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_partialProjection]

end Noncrossing

section Killed

variable {r : ℕ}

def killedVec (r n : ℕ) : Submodule ℂ (LetterVec N r) where
  carrier := {u | ∀ i < n, generator N r i *ᵥ u = 0}
  add_mem' hu hv i hi := by rw [mulVec_add, hu i hi, hv i hi, add_zero]
  zero_mem' _ _ := mulVec_zero _
  smul_mem' c _ hu i hi := by rw [mulVec_smul, hu i hi, smul_zero]

theorem partialProjection_mulVec_of_mem {n : ℕ} {u : LetterVec N r} (hu : u ∈ killedVec r n) :
    partialProjection N r n *ᵥ u = u := by
  induction n with
  | zero => simp [partialProjection, jonesWenzl]
  | succ n ih =>
    have h := ih fun i hi => hu i (by omega)
    simp only [partialProjection] at h ⊢
    rw [jonesWenzl, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h, hu n (by omega),
      mulVec_zero, smul_zero, sub_zero]

theorem partialProjection_mulVec_mem_killed (hN : 4 ≤ N) {n : ℕ} (hn : n ≤ 2 * r - 1)
    (v : LetterVec N r) : partialProjection N r n *ᵥ v ∈ killedVec r n := fun i hi => by
  rw [mulVec_mulVec, generator_mul_partialProjection hN hn hi, zero_mulVec]

theorem finrank_killedVec_le (hN : 4 ≤ N) {n : ℕ} (hn : n ≤ 2 * r - 1) :
    (finrank ℂ (killedVec (N := N) r n) : ℝ) ≤ (N : ℝ) ^ r * partialTrace N n := by
  set f := Matrix.toLin' (partialProjection N r n)
  have hidem : IsIdempotentElem f := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      partialProjection_mul_self hN hn]
  have hle : killedVec r n ≤ LinearMap.range f := fun u hu =>
    ⟨u, by simp [f, partialProjection_mulVec_of_mem hu]⟩
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
  rw [Matrix.trace_toLin'_eq, trace_partialProjection hN hn] at htr
  have hreal : ((N : ℝ) ^ r * partialTrace N n : ℝ) = finrank ℂ (LinearMap.range f) := by
    exact_mod_cast htr
  rw [hreal]
  exact_mod_cast Submodule.finrank_mono hle

noncomputable def projectedRaise (s n : ℕ) : LetterVec N s →ₗ[ℂ] LetterVec N (s + 1) :=
  Matrix.mulVecLin (partialProjection N (s + 1) n) ∘ₗ raiseVec s n

theorem lowerVec_mem_killed {s n : ℕ} (hn : n < 2 * s + 1) {v : LetterVec N (s + 1)}
    (hv : v ∈ killedVec (s + 1) n) : lowerVec s n v ∈ killedVec s (n - 1) := by
  intro i hi
  obtain _ | t := s
  · omega
  rw [generator_mulVec_eq (by omega)]
  have hzero : lowerVec t i (lowerVec (t + 1) n v) = 0 := by
    funext g
    rw [lowerVec_apply, lower_congr (m := t) (by omega) (fun J hJ => extend_lowerVec n v hJ)
      (by simp)]
    have := lower_lower (i := i) (j := n - 2) (by omega) (extend v) (List.ofFn g)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this]
    exact lower_eq_zero (m := t) (by omega)
      (fun J hJ => lower_extend_eq_zero (by omega) (hv i (by omega)) J (by omega)) (by simp)
  rw [hzero, map_zero]

theorem killedVec_le (hN : 4 ≤ N) {s n : ℕ} (hn : n < 2 * s + 1) :
    killedVec (s + 1) n ≤
      killedVec (s + 1) (n + 1) ⊔ (killedVec s (n - 1)).map (projectedRaise (N := N) s n) := by
  intro v hv
  have hp := partialProjection_mulVec_of_mem hv
  have hstep : partialProjection N (s + 1) (n + 1) *ᵥ v =
      v - coefficient N n • projectedRaise s n (lowerVec s n v) := by
    simp only [partialProjection] at hp ⊢
    rw [jonesWenzl, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hp,
      generator_mulVec_eq hn]
    rfl
  refine Submodule.mem_sup.2 ⟨_, partialProjection_mulVec_mem_killed hN (by omega) v,
    coefficient N n • projectedRaise s n (lowerVec s n v),
    Submodule.smul_of_tower_mem _ _ (Submodule.mem_map_of_mem (lowerVec_mem_killed hn hv)), ?_⟩
  rw [hstep, sub_add_cancel]

end Killed

section Counting

noncomputable def projectionTrace (N r n : ℕ) : ℝ := (N : ℝ) ^ r * partialTrace N n

theorem partialTrace_even (N y : ℕ) :
    partialTrace N (2 * y) = endedDimension (N : ℝ) y / (N : ℝ) ^ y := by
  simp [partialTrace]

theorem partialTrace_odd (N y : ℕ) :
    partialTrace N (2 * y + 1) = dimension (N : ℝ) (y + 1) / (N : ℝ) ^ (y + 1) := by
  simp [partialTrace, show (2 * y + 1) / 2 = y by omega, show (2 * y + 1) % 2 = 1 by omega]

theorem partialTrace_step (hN : N ≠ 0) (n : ℕ) :
    (N : ℝ) * partialTrace N n = N * partialTrace N (n + 1) + partialTrace N (n - 1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  obtain ⟨y, rfl | rfl⟩ := n.even_or_odd'
  · obtain _ | y := y
    · have h1 := partialTrace_odd N 0
      have h0 := partialTrace_even N 0
      norm_num [dimension, endedDimension] at h0 h1 ⊢
      rw [h0, h1]
      field_simp
      ring
    · rw [show 2 * (y + 1) - 1 = 2 * y + 1 by omega, partialTrace_even, partialTrace_odd,
        partialTrace_odd, dimension_eq_mul_sub _ (y + 1)]
      field_simp
      ring
  · rw [show 2 * y + 1 + 1 = 2 * (y + 1) by ring, show 2 * y + 1 - 1 = 2 * y by omega,
      partialTrace_odd, partialTrace_even, partialTrace_even, dimension_eq_add _ y]
    field_simp
    ring

theorem projectionTrace_step (hN : N ≠ 0) (s n : ℕ) :
    projectionTrace N (s + 1) n = projectionTrace N (s + 1) (n + 1) + projectionTrace N s (n - 1) := by
  simp only [projectionTrace, pow_succ]
  linear_combination (N : ℝ) ^ s * partialTrace_step hN n

noncomputable def ballot (r n : ℕ) : ℝ :=
  if r = 0 then 1 else (n + 2) / (r + 1) * ((2 * r - n - 1).choose r : ℝ)

theorem ballot_top {r : ℕ} (hr : r ≠ 0) : ballot r (2 * r - 1) = 0 := by
  simp [ballot, hr, show 2 * r - (2 * r - 1) - 1 = 0 by omega,
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)]

theorem ballot_zero (r : ℕ) : ballot r 0 = catalan r := by
  obtain _ | s := r
  · simp [ballot]
  have hcat := succ_mul_catalan_eq_centralBinom (s + 1)
  have hsym := Nat.choose_mul_succ_eq (2 * s + 1) (s + 1)
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  rw [show 2 * s + 1 + 1 - (s + 1) = s + 1 by omega, show 2 * s + 1 + 1 = 2 * (s + 1) by ring]
    at hsym
  have hcat' : ((s : ℝ) + 2) * catalan (s + 1) = ((2 * (s + 1)).choose (s + 1) : ℕ) := by
    exact_mod_cast hcat
  have hsym' : (((2 * s + 1).choose (s + 1) : ℕ) : ℝ) * 2 = ((2 * (s + 1)).choose (s + 1) : ℕ) := by
    have : (((2 * s + 1).choose (s + 1) : ℕ) : ℝ) * (2 * (s + 1)) =
        ((2 * (s + 1)).choose (s + 1) : ℕ) * (s + 1) := by exact_mod_cast hsym
    have hs : ((s : ℝ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hs (by linear_combination this)
  simp only [ballot, Nat.add_one_ne_zero, ↓reduceIte, show 2 * (s + 1) - 0 - 1 = 2 * s + 1 by omega]
  push_cast
  field_simp
  linear_combination hsym' - hcat'

theorem ballot_step {s n : ℕ} (hn : n < 2 * s + 1) :
    ballot (s + 1) n = ballot (s + 1) (n + 1) + ballot s (n - 1) := by
  obtain _ | t := s
  · obtain rfl : n = 0 := by omega
    norm_num [ballot]
  obtain _ | m := n
  · have hp := Nat.choose_succ_succ (2 * t + 2) (t + 1)
    have hr := Nat.choose_succ_right_eq (2 * t + 2) (t + 1)
    have hm := Nat.choose_mul_succ_eq (2 * t + 1) (t + 1)
    rw [show 2 * t + 2 - (t + 1) = t + 1 by omega] at hr
    rw [show 2 * t + 1 + 1 - (t + 1) = t + 1 by omega, show 2 * t + 1 + 1 = 2 * t + 2 by ring] at hm
    simp only [ballot, Nat.add_one_ne_zero, ↓reduceIte,
      show 2 * (t + 1 + 1) - 0 - 1 = 2 * t + 2 + 1 by omega,
      show 2 * (t + 1 + 1) - (0 + 1) - 1 = 2 * t + 2 by omega,
      show 2 * (t + 1) - (0 - 1) - 1 = 2 * t + 1 by omega, hp]
    have hr' : (((2 * t + 2).choose (t + 1 + 1) : ℕ) : ℝ) =
        ((2 * t + 2).choose (t + 1) : ℕ) * (t + 1) / (t + 2) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast hr
    have hm' : (((2 * t + 1).choose (t + 1) : ℕ) : ℝ) = ((2 * t + 2).choose (t + 1) : ℕ) / 2 := by
      rw [eq_div_iff (by norm_num)]
      have : (((2 * t + 1).choose (t + 1) : ℕ) : ℝ) * (2 * t + 2) =
          ((2 * t + 2).choose (t + 1) : ℕ) * (t + 1) := by exact_mod_cast hm
      have ht : ((t : ℝ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ ht (by linear_combination this)
    push_cast
    rw [hr', hm']
    field_simp
    ring
  · set K := 2 * t + 1 - m with hK
    have hp := Nat.choose_succ_succ K (t + 1)
    have key : (((K.choose (t + 1 + 1)) : ℕ) : ℝ) * (t + 2) = (K.choose (t + 1) : ℕ) * (t - m) := by
      rcases Nat.lt_or_ge K (t + 1) with h | h
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · have hr := Nat.choose_succ_right_eq K (t + 1)
        have : ((K - (t + 1) : ℕ) : ℝ) = t - m := by
          rw [Nat.cast_sub h, hK, Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [← this]
        exact_mod_cast hr
    simp only [ballot, Nat.add_one_ne_zero, ↓reduceIte,
      show 2 * (t + 1 + 1) - (m + 1) - 1 = K + 1 by omega,
      show 2 * (t + 1 + 1) - (m + 1 + 1) - 1 = K by omega,
      show 2 * (t + 1) - (m + 1 - 1) - 1 = K by omega, hp]
    have key' : (((K.choose (t + 1 + 1)) : ℕ) : ℝ) = (K.choose (t + 1) : ℕ) * (t - m) / (t + 2) := by
      rw [eq_div_iff (by positivity)]
      exact key
    push_cast
    rw [key']
    field_simp
    ring

end Counting

section Decomposition

variable (N) in
def HasDecomposition (r n : ℕ) : Prop :=
  ∃ A B : Submodule ℂ (LetterVec N r), killedVec r n ≤ A ⊔ B ∧ A ≤ noncrossingVec r ∧
    (∀ z ∈ noncrossingVec r, ∀ b ∈ B, z ⬝ᵥ b = 0) ∧ (finrank ℂ A : ℝ) ≤ ballot r n ∧
    (finrank ℂ B : ℝ) ≤ projectionTrace N r n - ballot r n

theorem hasDecomposition_zero : HasDecomposition N 0 0 := by
  refine ⟨⊤, ⊥, le_sup_of_le_left le_top, fun u _ => mem_noncrossingVec.2 ?_, by simp, ?_, ?_⟩
  · refine (IsNoncrossing.unit.smul (u isEmptyElim)).congr fun I hI => ?_
    rw [List.length_eq_zero_iff.1 hI]
    simp only [extend, List.length_nil, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, mul_one]
    exact congrArg u (Subsingleton.elim _ _)
  · simp [ballot]
  · simp [ballot, projectionTrace, partialTrace, endedDimension]

theorem hasDecomposition_top (hN : 4 ≤ N) (s : ℕ) : HasDecomposition N (s + 1) (2 * s + 1) := by
  have htop : ballot (s + 1) (2 * s + 1) = 0 := ballot_top (r := s + 1) (by omega)
  refine ⟨⊥, killedVec (s + 1) (2 * s + 1), le_sup_right, bot_le, fun z hz b hb => ?_, ?_, ?_⟩
  · rw [dotProduct_eq_pair, pair_comm]
    exact (mem_noncrossingVec.1 hz).pair_eq_zero_of_cut (by omega) (s + 1) (by omega) _
      fun i hi _ I hI => lower_extend_eq_zero hi (hb i (by omega)) I hI
  · simp [htop]
  · rw [htop, sub_zero, projectionTrace]
    exact finrank_killedVec_le hN (by omega)

theorem HasDecomposition.step (hN : 4 ≤ N) {s n : ℕ} (hn : n < 2 * s + 1)
    (h₁ : HasDecomposition N (s + 1) (n + 1)) (h₂ : HasDecomposition N s (n - 1)) :
    HasDecomposition N (s + 1) n := by
  obtain ⟨A₁, B₁, hX₁, hA₁, hB₁, hfA₁, hfB₁⟩ := h₁
  obtain ⟨A₂, B₂, hX₂, hA₂, hB₂, hfA₂, hfB₂⟩ := h₂
  set F := projectedRaise (N := N) s n
  refine ⟨A₁ ⊔ A₂.map F, B₁ ⊔ B₂.map F, ?_, ?_, fun z hz b hb => ?_, ?_, ?_⟩
  · refine (killedVec_le hN hn).trans ((sup_le_sup hX₁ (Submodule.map_mono hX₂)).trans ?_)
    rw [Submodule.map_sup]
    exact sup_le (sup_le_sup le_sup_left le_sup_left) (sup_le_sup le_sup_right le_sup_right)
  · exact sup_le hA₁ (Submodule.map_le_iff_le_comap.2 fun w hw =>
      partialProjection_mulVec_mem n (raiseVec_mem hn (hA₂ hw)))
  · obtain ⟨b₁, hb₁, b₂, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    rw [dotProduct_add, hB₁ z hz b₁ hb₁, zero_add]
    change z ⬝ᵥ (partialProjection N (s + 1) n *ᵥ raiseVec s n w) = 0
    rw [← partialProjection_mulVec_dotProduct, dotProduct_raiseVec hn]
    exact hB₂ _ (lowerVec_mem hn (partialProjection_mulVec_mem n hz)) w hw
  · have h₁ := Submodule.finrank_add_le_finrank_add_finrank A₁ (A₂.map F)
    have h₂ := Submodule.finrank_map_le F A₂
    have : (finrank ℂ ↥(A₁ ⊔ A₂.map F) : ℝ) ≤ finrank ℂ A₁ + finrank ℂ A₂ := by
      exact_mod_cast h₁.trans (by omega)
    rw [ballot_step hn]
    linarith
  · have h₁ := Submodule.finrank_add_le_finrank_add_finrank B₁ (B₂.map F)
    have h₂ := Submodule.finrank_map_le F B₂
    have : (finrank ℂ ↥(B₁ ⊔ B₂.map F) : ℝ) ≤ finrank ℂ B₁ + finrank ℂ B₂ := by
      exact_mod_cast h₁.trans (by omega)
    rw [ballot_step hn, projectionTrace_step (by omega)]
    linarith

theorem hasDecomposition (hN : 4 ≤ N) (r : ℕ) : ∀ n ≤ 2 * r - 1, HasDecomposition N r n := by
  induction r with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact hasDecomposition_zero
  | succ s ih =>
    have key : ∀ d n, n + d = 2 * s + 1 → HasDecomposition N (s + 1) n := by
      intro d
      induction d with
      | zero =>
        intro n hn
        obtain rfl : n = 2 * s + 1 := by omega
        exact hasDecomposition_top hN s
      | succ d ihd =>
        intro n hn
        exact HasDecomposition.step hN (by omega) (ihd (n + 1) (by omega)) (ih (n - 1) (by omega))
    intro n hn
    exact key (2 * s + 1 - n) n (by omega)

theorem finrank_noncrossingVec (hN : 4 ≤ N) (r : ℕ) :
    finrank ℂ (noncrossingVec (N := N) r) = catalan r := by
  obtain ⟨A, B, hX, hA, hB, hfA, hfB⟩ := hasDecomposition hN r 0 (Nat.zero_le _)
  have htop : killedVec (N := N) r 0 = ⊤ :=
    eq_top_iff.2 fun _ _ i hi => absurd hi (Nat.not_lt_zero i)
  rw [htop] at hX
  have hNC : noncrossingVec r = A := by
    refine le_antisymm (fun z hz => ?_) hA
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hX (Submodule.mem_top (x := z)))
    subst hab
    have hbNC : b ∈ noncrossingVec r := by simpa using sub_mem hz (hA ha)
    rw [dotProduct_star_self_eq_zero.1 (hB _ (star_mem_noncrossingVec hbNC) b hb), add_zero]
    exact ha
  have hsum := Submodule.finrank_add_le_finrank_add_finrank A B
  have hfull : finrank ℂ ↥(A ⊔ B) = N ^ r := by
    rw [eq_top_iff.2 hX, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  rw [hfull] at hsum
  have hsum' : (N : ℝ) ^ r ≤ finrank ℂ A + finrank ℂ B := by exact_mod_cast hsum
  rw [ballot_zero] at hfA hfB
  have hpt : projectionTrace N r 0 = (N : ℝ) ^ r := by
    simp [projectionTrace, partialTrace, endedDimension]
  rw [hpt] at hfB
  rw [hNC]
  exact_mod_cast le_antisymm (by exact_mod_cast hfA) (by linarith : (catalan r : ℝ) ≤ finrank ℂ A)

end Decomposition

theorem banicaCollins_2007_proposition_4_1_catalan (hN : 4 ≤ N) (k : ℕ) :
    finrank ℂ (noncrossingSpace N k) = catalan k := by
  have hmap : (noncrossingVec k).map (extendLinear k) = noncrossingSpace N k := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun z hz => ?_
    have heq : extendLinear k (restrictLinear k z) = z := funext fun I => by
      by_cases hI : I.length = k
      · exact extend_restrict z hI
      · exact (extend_eq_zero _ hI).trans (hz.2 I hI).symm
    refine ⟨restrictLinear k z, ?_, heq⟩
    change extendLinear k (restrictLinear k z) ∈ noncrossingSpace N k
    rw [heq]
    exact hz
  rw [← hmap, ← finrank_noncrossingVec hN k]
  exact (Submodule.equivMapOfInjective _ extendLinear_injective _).finrank_eq.symm

end MaxQSub.General
