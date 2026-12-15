import MaxQSub.General.Difference
import Mathlib.Analysis.InnerProductSpace.Completion

namespace MaxQSub.General

open scoped InnerProductSpace ComplexOrder
open Matrix Function

namespace MagicUnitary

universe v

variable {N : ℕ} {A : Type v} [CStarAlgebra A] {M : MagicUnitary N A} {x : ℝ}

def IsPolynomial (M : MagicUnitary N A) (a : A) : Prop := a ∈ M.eval.range

theorem isPolynomial_one : M.IsPolynomial 1 := M.eval.range.one_mem

theorem IsPolynomial.mul {a b : A} (ha : M.IsPolynomial a) (hb : M.IsPolynomial b) :
    M.IsPolynomial (a * b) := M.eval.range.mul_mem ha hb

theorem IsPolynomial.add {a b : A} (ha : M.IsPolynomial a) (hb : M.IsPolynomial b) :
    M.IsPolynomial (a + b) := M.eval.range.add_mem ha hb

theorem IsPolynomial.sub {a b : A} (ha : M.IsPolynomial a) (hb : M.IsPolynomial b) :
    M.IsPolynomial (a - b) := M.eval.range.sub_mem ha hb

theorem IsPolynomial.smul {a : A} (c : ℂ) (ha : M.IsPolynomial a) : M.IsPolynomial (c • a) :=
  M.eval.range.smul_mem ha c

theorem IsPolynomial.sum {κ : Type*} {s : Finset κ} {a : κ → A}
    (h : ∀ i ∈ s, M.IsPolynomial (a i)) : M.IsPolynomial (∑ i ∈ s, a i) :=
  M.eval.range.sum_mem h

theorem IsPolynomial.star {a : A} (ha : M.IsPolynomial a) : M.IsPolynomial (star a) := by
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, hg, -⟩ := M.exists_star f
  exact ⟨g, hg.symm⟩

theorem isPolynomial_u (i j : Fin N) : M.IsPolynomial (M.u i j) :=
  ⟨FreeAlgebra.ι ℂ (i, j), by simp [eval]⟩

theorem isPolynomial_coeff (I J : Word N) : M.IsPolynomial (M.coeff I J) := by
  obtain ⟨f, hf, -⟩ := M.exists_coeff_eq_eval I J
  exact ⟨f, hf.symm⟩

theorem isPolynomial_character : M.IsPolynomial M.character :=
  .sum fun a _ => isPolynomial_u a a

theorem character_star : star M.character = M.character := by
  simp [character, star_u]

namespace SpectralState

variable (φ : M.SpectralState x)

theorem nonneg_of_isPolynomial {a : A} (ha : M.IsPolynomial a) : 0 ≤ φ.φ (star a * a) := by
  obtain ⟨f, rfl⟩ := ha
  exact φ.nonneg f

theorem map_star_mul {a b : A} (ha : M.IsPolynomial a) (hb : M.IsPolynomial b) :
    star (φ.φ (star a * b)) = φ.φ (star b * a) := by
  have real : ∀ {c : A}, M.IsPolynomial c → (φ.φ (star c * c)).im = 0 := fun hc =>
    (Complex.le_def.1 (φ.nonneg_of_isPolynomial hc)).2.symm
  have h₁ := real (ha.add hb)
  have h₂ := real (ha.add (hb.smul Complex.I))
  simp only [star_add, add_mul, mul_add, map_add, star_smul, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, Complex.add_im, real ha, real hb, Complex.star_def, Complex.conj_I,
    Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h₁ h₂
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

noncomputable abbrev core : PreInnerProductSpace.Core ℂ (Poly N) where
  inner f g := φ.φ (star (M.eval f) * M.eval g)
  conj_inner_symm f g := φ.map_star_mul ⟨g, rfl⟩ ⟨f, rfl⟩
  re_inner_nonneg f := (Complex.le_def.1 (φ.nonneg f)).1
  add_left f g h := by simp [add_mul]
  smul_left f g r := by simp

structure IsRepresentation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (φ : M.SpectralState x) (ι : A →ₗ[ℂ] H) : Prop where
  inner_eq : ∀ a b, M.IsPolynomial a → M.IsPolynomial b → ⟪ι a, ι b⟫_ℂ = φ.φ (star a * b)

theorem exists_representation : ∃ (H : Type) (_ : NormedAddCommGroup H)
    (_ : InnerProductSpace ℂ H) (ι : A →ₗ[ℂ] H), φ.IsRepresentation ι := by
  let _ : SeminormedAddCommGroup (Poly N) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (Poly N) _ _ _ φ.core
  let _ : InnerProductSpace ℂ (Poly N) := InnerProductSpace.ofCore φ.core
  let e : Poly N →ₗ[ℂ] A := M.eval.toLinearMap
  obtain ⟨σ, hσ⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  let π : Poly N →ₗ[ℂ] SeparationQuotient (Poly N) :=
    (SeparationQuotient.mkCLM ℂ (Poly N)).toLinearMap
  obtain ⟨ι, hι⟩ := LinearMap.exists_extend (π ∘ₗ σ)
  refine ⟨SeparationQuotient (Poly N), inferInstance, inferInstance, ι, ⟨fun a b ha hb => ?_⟩⟩
  have h : ∀ c (hc : M.IsPolynomial c), ∃ f, M.eval f = c ∧ ι c = SeparationQuotient.mk f :=
    fun c hc => ⟨σ ⟨c, hc⟩, congrArg Subtype.val (LinearMap.congr_fun hσ ⟨c, hc⟩),
      LinearMap.congr_fun hι ⟨c, hc⟩⟩
  obtain ⟨f, rfl, hf⟩ := h a ha
  obtain ⟨g, rfl, hg⟩ := h b hb
  rw [hf, hg, SeparationQuotient.inner_mk_mk]
  rfl

end SpectralState

section Right

variable (M) in
def right (K : Word N) : A :=
  M.coeff (K.drop (K.length / 2)).reverse (K.take (K.length - K.length / 2))

theorem right_append {I K : Word N} (h : I.length = K.length) :
    M.right (I ++ K.reverse) = M.coeff K I := by
  have h₁ : (I ++ K.reverse).length / 2 = I.length := by simp; omega
  have h₂ : (I ++ K.reverse).length - I.length = I.length := by simp; omega
  rw [right, h₁, h₂]
  simp

theorem right_middle {I K : Word N} (h : I.length = K.length) (a : Fin N) :
    M.right (I ++ a :: K.reverse) = M.coeff K I * M.u a a := by
  have h₁ : (I ++ a :: K.reverse).length / 2 = I.length := by simp; omega
  have h₂ : (I ++ a :: K.reverse).length - I.length = (I ++ [a]).length := by simp; omega
  have h₃ : I ++ a :: K.reverse = I ++ [a] ++ K.reverse := by simp
  rw [right, h₁, h₂, List.drop_left, h₃, List.take_left]
  simp [coeff_append, h, coeff]

theorem right_nil : M.right [] = 1 := by simp [right, coeff]

theorem right_singleton (a : Fin N) : M.right [a] = M.u a a := by simp [right, coeff]

theorem right_ends (i j : Fin N) (K : Word N) :
    M.right (i :: (K ++ [j])) = M.u j i * M.right K := by
  have h₁ : (i :: (K ++ [j])).length / 2 = K.length / 2 + 1 := by simp; omega
  have h₂ : (i :: (K ++ [j])).length - (K.length / 2 + 1) = K.length - K.length / 2 + 1 := by
    simp; omega
  rw [right, right, h₁, h₂, List.drop_succ_cons, List.take_succ_cons,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
    List.reverse_append]
  rfl

theorem right_split {I L : Word N} (X : Word N) (h : I.length = L.length) :
    M.right (I ++ X ++ L.reverse) = M.coeff L I * M.right X := by
  induction I generalizing L with
  | nil => simp [List.length_eq_zero_iff.1 h.symm, coeff]
  | cons i I ih =>
    obtain ⟨l, L, rfl⟩ := List.exists_cons_of_length_pos (by simp at h; omega : 0 < L.length)
    have := right_ends (M := M) i l (I ++ X ++ L.reverse)
    rw [ih (by simpa using h)] at this
    simpa [coeff, mul_assoc] using this

theorem isPolynomial_right (K : Word N) : M.IsPolynomial (M.right K) := isPolynomial_coeff _ _

def wrap (M : MagicUnitary N A) (F : Word N → A) : Word N → A
  | [] => 0
  | i :: K => M.u ((i :: K).getLast (by simp)) i * F K.dropLast

theorem wrap_ends (F : Word N → A) (i j : Fin N) (K : Word N) :
    M.wrap F (i :: (K ++ [j])) = M.u j i * F K := by
  simp [wrap]

theorem lower_wrap {i : ℕ} (F : Word N → A) (a b : Fin N) {K : Word N}
    (hi : i < 2 * K.length + 1) :
    lower (i + 2) (M.wrap F) (a :: (K ++ [b])) = M.u b a * lower i F K := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, lower_even, lower_even, cap_cons]
    have := lower_append_right (i := 2 * x) (fun J => M.wrap F (a :: J)) hi [b]
    simp only [lower_even, wrap_ends] at this
    rw [this]
    exact (map_cap (LinearMap.mulLeft ℂ (M.u b a)) x F K).symm
  · rw [show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring, lower_odd, lower_odd, merge_cons]
    have := lower_append_right (i := 2 * x + 1) (fun J => M.wrap F (a :: J)) hi [b]
    simp only [lower_odd, wrap_ends] at this
    rw [this]
    exact (map_merge (LinearMap.mulLeft ℂ (M.u b a)) x F K).symm

theorem raise_wrap {i : ℕ} (F : Word N → A) (a b : Fin N) {K : Word N}
    (hi : i + 1 < 2 * K.length) :
    raise (i + 2) (M.wrap F) (a :: (K ++ [b])) = M.u b a * raise i F K := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, raise_even, raise_even, single_cons]
    have := raise_prefix (i := 2 * x) (fun J => M.wrap F (a :: J)) hi [b]
    simp only [raise_even, wrap_ends] at this
    rw [this]
    exact (map_single (LinearMap.mulLeft ℂ (M.u b a)) x F K).symm
  · rw [show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring, raise_odd, raise_odd, dup_cons]
    have := raise_prefix (i := 2 * x + 1) (fun J => M.wrap F (a :: J)) hi [b]
    simp only [raise_odd, wrap_ends] at this
    rw [this]
    exact (map_dup (LinearMap.mulLeft ℂ (M.u b a)) x F K).symm

theorem exists_ends {K : Word N} (h : 2 ≤ K.length) : ∃ a L b, K = a :: (L ++ [b]) := by
  obtain ⟨a, K, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < K.length)
  obtain ⟨L, b, rfl⟩ := List.eq_nil_or_concat' K |>.resolve_left (by rintro rfl; simp at h)
  exact ⟨a, L, b, rfl⟩

theorem u_mul_right_cons (a b : Fin N) (K : Word N) :
    M.u b a * M.right (a :: K) = dup K.length M.right (a :: (K ++ [b])) := by
  rcases List.eq_nil_or_concat' K with rfl | ⟨K, l, rfl⟩
  · by_cases h : a = b
    · simp [right_singleton, h, M.idem]
    · simp [right_singleton, h, M.col_orth a (Ne.symm h)]
  · have := dup_append M.right (a :: K) [] l b
    rw [right_ends, show (K ++ [l]).length = (a :: K).length by simp,
      show a :: (K ++ [l] ++ [b]) = a :: K ++ [l, b] by simp, this, ← mul_assoc]
    by_cases h : l = b
    · simp [h, M.idem, right_ends]
    · simp [h, M.col_orth a (Ne.symm h)]

theorem u_mul_right_snoc (a b : Fin N) (K : Word N) :
    M.u b a * M.right (K ++ [b]) = dup 0 M.right (a :: (K ++ [b])) := by
  rcases K with _ | ⟨l, K⟩
  · by_cases h : a = b
    · simp [right_singleton, h, M.idem]
    · simp [right_singleton, h, M.row_orth b h]
  · rw [List.cons_append, right_ends, dup_zero, ← mul_assoc]
    by_cases h : a = l
    · simp [h, M.idem, right_ends]
    · simp [h, M.row_orth b h]

theorem exists_raise_right {p : ℕ} : ∀ i < 2 * p + 1, i ≠ p → p ≠ 0 → ∃ j < 2 * p - 1,
    ∃ F : Word N → A, ∀ K, K.length = p → lower i M.right K = raise j F K := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro i hi hip hp
    by_cases h0 : i = 0
    · refine ⟨2 * (p - 1), by omega, M.right, fun K hK => ?_⟩
      obtain ⟨L, b, rfl⟩ := List.eq_nil_or_concat' K |>.resolve_left (by rintro rfl; simp at hK; omega)
      have := single_append M.right L [] b
      rw [raise_even, show p - 1 = L.length by simp at hK; omega, this, h0, ← mul_zero 2,
        lower_even, cap_zero]
      simp only [right_ends, ← Finset.sum_mul, M.row, one_mul, List.append_nil]
    by_cases hlast : i = 2 * p
    · refine ⟨2 * 0, by omega, M.right, fun K hK => ?_⟩
      obtain ⟨a, K, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < K.length)
      have := cap_append M.right (a :: K) []
      rw [hK, List.append_nil] at this
      rw [raise_even, single_zero, hlast, lower_even, this]
      simp only [List.cons_append, right_ends, ← Finset.sum_mul, M.col, one_mul]
    by_cases h1 : i = 1
    · refine ⟨2 * (p - 2) + 1, by omega, M.right, fun K hK => ?_⟩
      obtain ⟨a, L, b, rfl⟩ := exists_ends (K := K) (by omega)
      rw [h1, show 1 = 2 * 0 + 1 by rfl, lower_odd, merge_zero, raise_odd, ← List.cons_append,
        right_ends, u_mul_right_cons, show p - 2 = L.length by simp at hK; omega]
      rfl
    by_cases hpen : i = 2 * p - 1
    · refine ⟨2 * 0 + 1, by omega, M.right, fun K hK => ?_⟩
      obtain ⟨a, L, b, rfl⟩ := exists_ends (K := K) (by omega)
      have := merge_append M.right (a :: L) [] b
      rw [hpen, show 2 * p - 1 = 2 * (a :: L).length + 1 by simp at hK ⊢; omega, lower_odd,
        ← List.cons_append, this, raise_odd, List.cons_append, List.cons_append,
        ← u_mul_right_snoc, show L ++ [b, b] = L ++ [b] ++ [b] by simp, right_ends]
    obtain ⟨j, hj, F, hF⟩ := ih (p - 2) (by omega) (i - 2) (by omega) (by omega) (by omega)
    refine ⟨j + 2, by omega, M.wrap F, fun K hK => ?_⟩
    obtain ⟨a, L, b, rfl⟩ := exists_ends (K := K) (by omega)
    have hL : L.length = p - 2 := by simp at hK; omega
    rw [raise_wrap _ _ _ (by omega), ← hF L hL, ← lower_wrap _ _ _ (by omega),
      show i - 2 + 2 = i by omega]
    refine lower_congr (m := p) hi (fun J hJ => ?_) hK
    obtain ⟨a, L, b, rfl⟩ := exists_ends (K := J) (by omega)
    rw [wrap_ends, right_ends]

theorem lower_right_even {I L : Word N} (h : I.length = L.length) :
    lower (2 * I.length) M.right (I ++ L.reverse) = M.right (I ++ L.reverse) * M.character := by
  rw [lower_even, cap_append, right_append h, character, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => right_middle h a

theorem lower_right_odd {I L : Word N} (h : I.length = L.length) (a : Fin N) :
    lower (2 * I.length + 1) M.right (I ++ a :: L.reverse) = M.right (I ++ a :: L.reverse) := by
  have := right_append (M := M) (I := I ++ [a]) (K := L ++ [a]) (by simp [h])
  rw [lower_odd, merge_append, right_middle h,
    show I ++ a :: a :: L.reverse = I ++ [a] ++ (L ++ [a]).reverse by simp, this,
    coeff_append _ h.symm]
  simp [coeff]

theorem sum_star_coeff_mul_coeff {j : ℕ} {I I' : Word N} (hI : I.length = j)
    (hI' : I'.length = j) :
    ∑ L ∈ words N j, star (M.coeff L I) * M.coeff L I' = if I = I' then 1 else 0 := by
  induction j generalizing I I' with
  | zero => simp [sum_words_zero, List.length_eq_zero_iff.1 hI, List.length_eq_zero_iff.1 hI', coeff]
  | succ j ih =>
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    obtain ⟨b, K, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I'.length)
    have hterm : ∀ l, ∀ L ∈ words N j, star (M.coeff (l :: L) (a :: I)) * M.coeff (l :: L) (b :: K) =
        if a = b then star (M.coeff L I) * M.u l a * M.coeff L K else 0 := fun l L _ => by
      rw [coeff, coeff, star_mul, star_u, mul_assoc, ← mul_assoc (M.u l a)]
      split_ifs with h
      · rw [← h, M.idem, mul_assoc]
      · rw [M.row_orth l h, zero_mul, mul_zero]
    rw [sum_words_succ, Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl (hterm l)]
    by_cases h : a = b
    · simp only [h, ite_true, List.cons.injEq, true_and]
      rw [Finset.sum_comm, ← ih (by simpa using hI) (by simpa using hI')]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, M.col, mul_one]
    · simp [h]

theorem sum_coeff_mul_star_coeff {j : ℕ} {I I' : Word N} (hI : I.length = j)
    (hI' : I'.length = j) :
    ∑ L ∈ words N j, M.coeff L I * star (M.coeff L I') = if I = I' then 1 else 0 := by
  have := sum_star_coeff_mul_coeff (M := M) (I := I.reverse) (I' := I'.reverse) (j := j)
    (by simpa using hI) (by simpa using hI')
  rw [← sum_words_reverse] at this
  simp only [List.reverse_inj] at this
  rw [← this]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [mem_words] at hL
  rw [← star_coeff _ (hL.trans hI.symm), ← star_coeff _ (hL.trans hI'.symm), star_star]

end Right

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r t j δ ε : ℕ}

theorem matrixForm_eq_sum_words (B : LetterMatrix N r) (a : Word N → H) : matrixForm B a =
    ∑ I ∈ words N r, ∑ K ∈ words N r, vec B (I ++ K.reverse) * ⟪a I, a K⟫_ℂ := by
  simp [matrixForm, sum_words_eq_sum_ofFn, vec_ofFn]

theorem dot_transform_right {B : LetterMatrix N r} (hB : star B = B) (c v : Word N → H) :
    dot r c (transform B v) = dot r (transform B c) v := by
  have h : ∀ g h, star (B g h) = B h g := fun g h => congrFun (congrFun hB h) g
  simp only [dot, sum_words_eq_sum_ofFn, transform, vec_ofFn, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h' _ => by
    rw [← Complex.star_def, h]

theorem transform_of_isKilled {q : ℕ} (hq : q ≤ 2 * r - 1) {c : Word N → H} (hc : IsKilled q r c)
    {I : Word N} (hI : I.length = r) : transform (partialProjection N r q) c I = c I := by
  obtain ⟨g, rfl⟩ := exists_ofFn hI
  refine ext_inner_left ℂ fun ξ => ?_
  let L : H →ₗ[ℂ] ℂ := (innerSL ℂ ξ).toLinearMap
  have hkill : ∀ i < q, generator N r i *
      (of fun g _ => L (c (List.ofFn g)) : LetterMatrix N r) = 0 := fun i hi => by
    ext g' h
    have hmul := generator_mulVec (r := r) (i := i) (by omega) (fun K => L (c K)) g'
    have hlower : ∀ K : Word N, K.length = r - 1 → lower i (fun J => L (c J)) K = 0 := fun K hK => by
      have := hc i hi K (by omega)
      obtain ⟨y, rfl | rfl⟩ := i.even_or_odd'
      · rw [lower_even] at this ⊢
        rw [← map_cap, this, map_zero]
      · rw [lower_odd] at this ⊢
        rw [← map_merge, this, map_zero]
    exact hmul.trans ((raise_congr (n := r - 1) (S := 0) i hlower (by simp; omega)).trans
      (raise_eq_zero (T := 0) (n := r - 1) (I := List.ofFn g') i (fun _ _ => rfl)
        (by simp; omega)))
  have := congrFun (congrFun (partialProjection_mul hkill) g) g
  simp only [transform, vec_ofFn, inner_sum, inner_smul_right]
  simpa [Matrix.mul_apply, L] using this

theorem norm_sum_dot_le (hN : 4 ≤ N) {q : ℕ} (hq : q ≤ 2 * r - 1) {c : Word N → H}
    (hc : ∀ K, K.length = t → IsKilled q r fun I => c (I ++ K)) (v : Word N → Word N → H) :
    ‖∑ K ∈ words N t, dot r (fun I => c (I ++ K)) (v K)‖ ^ 2 ≤ mass (r + t) c *
      (∑ K ∈ words N t, matrixForm (partialProjection N r q) (v K)).re := by
  set B := partialProjection N r q
  have hstar : star B = B := star_partialProjection q
  have hmul : B * B = B := partialProjection_mul_self hN hq
  have hform : ∀ K, matrixForm B (v K) = mass r (transform B (v K)) := fun K => by
    rw [← dot_self, dot_transform, hstar, hmul]
  have hdot : ∀ K ∈ words N t, dot r (fun I => c (I ++ K)) (v K) =
      dot r (fun I => c (I ++ K)) (transform B (v K)) := fun K hK => by
    rw [dot_transform_right hstar]
    exact Finset.sum_congr rfl fun I hI => by
      rw [transform_of_isKilled hq (hc K (mem_words.1 hK)) (mem_words.1 hI)]
  rw [Finset.sum_congr rfl hdot, Finset.sum_congr rfl fun K _ => hform K, ← Complex.ofReal_sum,
    Complex.ofReal_re]
  calc _ ≤ (∑ K ∈ words N t, √(mass r fun I => c (I ++ K)) * √(mass r (transform B (v K)))) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ => ?_)
        rw [← Real.sqrt_mul (mass_nonneg _ _)]
        exact Real.le_sqrt_of_sq_le (norm_dot_le _ _ _)
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        simp only [Real.sq_sqrt (mass_nonneg _ _)]
        congr 1
        rw [mass, sum_words_add, Finset.sum_comm]
        rfl

noncomputable def partialClosure (B : LetterMatrix N r) (j : ℕ) (D E : Word N) : ℂ :=
  ∑ I ∈ words N j, vec B (I ++ D ++ (I ++ E).reverse)

theorem norm_sum_coeff_le (hN : 4 ≤ N) (φ : M.SpectralState x) {ι : A →ₗ[ℂ] H}
    (hι : φ.IsRepresentation ι) {q : ℕ}
    (hq : q ≤ 2 * (j + δ) - 1) {c : Word N → H}
    (hc : ∀ K, K.length = ε + j → IsKilled q (j + δ) fun I => c (I ++ K))
    {g : Word N → Word N → A} (hg : ∀ D E, M.IsPolynomial (g D E)) :
    ‖∑ I ∈ words N j, ∑ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
      ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * g D E)⟫_ℂ‖ ^ 2 ≤
        mass (j + δ + (ε + j)) c * (∑ E ∈ words N ε, ∑ D ∈ words N δ, ∑ D' ∈ words N δ,
          partialClosure (partialProjection N (j + δ) q) j D D' * φ.φ (star (g D E) * g D' E)).re := by
  set B := partialProjection N (j + δ) q
  let v : Word N → Word N → H := fun K I =>
    ι (M.coeff (K.drop ε).reverse (I.take j) * g (I.drop j) (K.take ε))
  have hv : ∀ I ∈ words N j, ∀ D, ∀ E ∈ words N ε, ∀ L,
      v (E ++ L.reverse) (I ++ D) = ι (M.coeff L I * g D E) := fun I hI D E hE L => by
    rw [mem_words] at hI hE
    simp [v, ← hI, ← hE]
  have hsum : ∀ f : Word N → ℂ, ∑ K ∈ words N (ε + j), f K =
      ∑ E ∈ words N ε, ∑ L ∈ words N j, f (E ++ L.reverse) := fun f => by
    rw [sum_words_add]
    exact Finset.sum_congr rfl fun E _ => (sum_words_reverse j fun L => f (E ++ L)).symm
  have := norm_sum_dot_le hN hq hc v
  have hleft : ∑ K ∈ words N (ε + j), dot (j + δ) (fun I => c (I ++ K)) (v K) =
      ∑ I ∈ words N j, ∑ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
        ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * g D E)⟫_ℂ := by
    simp only [dot, sum_words_add j δ]
    rw [hsum]
    calc _ = ∑ E ∈ words N ε, ∑ L ∈ words N j, ∑ I ∈ words N j, ∑ D ∈ words N δ,
          ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * g D E)⟫_ℂ :=
          Finset.sum_congr rfl fun E hE => Finset.sum_congr rfl fun L _ =>
            Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun D _ => by
              rw [hv I hI D E hE L]
      _ = ∑ I ∈ words N j, ∑ L ∈ words N j, ∑ E ∈ words N ε, ∑ D ∈ words N δ,
          ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * g D E)⟫_ℂ := by
          rw [Finset.sum_comm, Finset.sum_congr rfl fun L _ => Finset.sum_comm, Finset.sum_comm]
      _ = _ := Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun L _ => Finset.sum_comm
  have hright : ∑ K ∈ words N (ε + j), matrixForm B (v K) =
      ∑ E ∈ words N ε, ∑ D ∈ words N δ, ∑ D' ∈ words N δ,
        partialClosure B j D D' * φ.φ (star (g D E) * g D' E) := by
    rw [hsum]
    refine Finset.sum_congr rfl fun E hE => ?_
    have hterm : ∀ L ∈ words N j, matrixForm B (v (E ++ L.reverse)) =
        ∑ I ∈ words N j, ∑ D ∈ words N δ, ∑ I' ∈ words N j, ∑ D' ∈ words N δ,
          vec B (I ++ D ++ (I' ++ D').reverse) *
            φ.φ (star (g D E) * (star (M.coeff L I) * M.coeff L I') * g D' E) := fun L _ => by
      rw [matrixForm_eq_sum_words]
      simp only [sum_words_add j δ]
      refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun D _ =>
        Finset.sum_congr rfl fun I' hI' => Finset.sum_congr rfl fun D' _ => ?_
      rw [hv I hI D E hE L, hv I' hI' D' E hE L, hι.inner_eq _ _ ((isPolynomial_coeff _ _).mul (hg _ _))
        ((isPolynomial_coeff _ _).mul (hg _ _)), star_mul]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    calc _ = ∑ I ∈ words N j, ∑ D ∈ words N δ, ∑ I' ∈ words N j, ∑ D' ∈ words N δ,
          vec B (I ++ D ++ (I' ++ D').reverse) * φ.φ (star (g D E) *
            (∑ L ∈ words N j, star (M.coeff L I) * M.coeff L I') * g D' E) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D' _ => ?_
          rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ∑ I ∈ words N j, ∑ D ∈ words N δ, ∑ D' ∈ words N δ,
          vec B (I ++ D ++ (I ++ D').reverse) * φ.φ (star (g D E) * g D' E) := by
          refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_eq_single_of_mem I hI]
          · exact Finset.sum_congr rfl fun D' _ => by
              rw [sum_star_coeff_mul_coeff (mem_words.1 hI) (mem_words.1 hI), ite_eq_left rfl, mul_one]
          · exact fun I' hI' hne => Finset.sum_eq_zero fun D' _ => by
              rw [sum_star_coeff_mul_coeff (mem_words.1 hI) (mem_words.1 hI'), ite_eq_right hne.symm]
              simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun D' _ => by rw [partialClosure, Finset.sum_mul]
  rwa [hleft, hright] at this

theorem dot_right {ι : A →ₗ[ℂ] H} (c : Word N → H) :
    dot (j + δ + (ε + j)) c (fun K => ι (M.right K)) =
      ∑ I ∈ words N j, ∑ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
        ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * M.right (D ++ E))⟫_ℂ := by
  rw [dot, sum_words_add, sum_words_add]
  refine Finset.sum_congr rfl fun I hI => ?_
  calc _ = ∑ D ∈ words N δ, ∑ E ∈ words N ε, ∑ L ∈ words N j,
        ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * M.right (D ++ E))⟫_ℂ := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [sum_words_add]
        refine Finset.sum_congr rfl fun E _ => ?_
        rw [← sum_words_reverse]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [← right_split _ ((mem_words.1 hI).trans (mem_words.1 hL).symm)]
        simp only [List.append_assoc]
    _ = _ := by
        rw [Finset.sum_congr rfl fun D _ => Finset.sum_comm, Finset.sum_comm]

theorem norm_dot_right_le (hN : 4 ≤ N) (φ : M.SpectralState x) {ι : A →ₗ[ℂ] H}
    (hι : φ.IsRepresentation ι) {q : ℕ}
    (hq : q ≤ 2 * (j + δ) - 1) {c : Word N → H}
    (hc : ∀ K, K.length = ε + j → IsKilled q (j + δ) fun I => c (I ++ K))
    {g : Word N → Word N → A} (hg : ∀ D E, M.IsPolynomial (g D E))
    (hvanish : ∀ I ∈ words N j, ∀ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
      ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * (M.right (D ++ E) - g D E))⟫_ℂ = 0) :
    ‖dot (j + δ + (ε + j)) c (fun K => ι (M.right K))‖ ^ 2 ≤ mass (j + δ + (ε + j)) c *
      (∑ E ∈ words N ε, ∑ D ∈ words N δ, ∑ D' ∈ words N δ,
        partialClosure (partialProjection N (j + δ) q) j D D' * φ.φ (star (g D E) * g D' E)).re := by
  have := norm_sum_coeff_le hN φ hι hq hc hg
  rwa [dot_right, show ∑ I ∈ words N j, ∑ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
      ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * M.right (D ++ E))⟫_ℂ =
    ∑ I ∈ words N j, ∑ L ∈ words N j, ∑ D ∈ words N δ, ∑ E ∈ words N ε,
      ⟪c (I ++ D ++ (E ++ L.reverse)), ι (M.coeff L I * g D E)⟫_ℂ from
    Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun L hL => by
      rw [← sub_eq_zero, ← hvanish I hI L hL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun E _ => by rw [← inner_sub_right, ← map_sub, ← mul_sub]]

end Core

section Closures

variable {j : ℕ}

theorem partialClosure_nil (B : LetterMatrix N j) : partialClosure B j [] [] = trace B := by
  simp [partialClosure, ← closure_vec, closure_two_mul]

theorem sum_partialClosure (B : LetterMatrix N (j + 1)) :
    ∑ d, partialClosure B j [d] [d] = trace B := by
  rw [← closure_vec, closure_two_mul, sum_words_snoc, Finset.sum_comm]
  rfl

theorem partialClosure_perm {B : LetterMatrix N (j + 1)} (hB : IsNoncrossing (2 * (j + 1)) (vec B))
    (σ : Equiv.Perm (Fin N)) (d e : Fin N) :
    partialClosure B j [σ d] [σ e] = partialClosure B j [d] [e] := by
  rw [partialClosure, ← sum_words_map σ]
  refine Finset.sum_congr rfl fun I hI => ?_
  simpa using hB.map_perm σ (I := I ++ [d] ++ (I ++ [e]).reverse) (by simp [mem_words.1 hI]; omega)

theorem partialClosure_self {B : LetterMatrix N (j + 1)} (hB : IsNoncrossing (2 * (j + 1)) (vec B))
    {d : ℝ} (ht : trace B = d) (a : Fin N) : partialClosure B j [a] [a] = (d / N : ℝ) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos a).ne'
  have := sum_partialClosure B
  rw [Finset.sum_congr rfl fun b _ => by
    simpa using partialClosure_perm hB (Equiv.swap a b) a a, ht] at this
  push_cast
  rw [eq_div_iff hN, ← this]
  simp [mul_comm]

theorem partialClosure_ended (hN : 4 ≤ N) (d e : Fin N) :
    partialClosure (partialProjection N (j + 1) (2 * j)) j [d] [e] =
      if d = e then ((endedDimension (N : ℝ) j : ℝ) : ℂ) else 0 := by
  have hpos : (N : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · rw [← h, partialClosure_self (isNoncrossing_vec_partialProjection (by omega))
      (trace_endedProjection hN j), mul_div_cancel_left₀ _ hpos]
  · refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨g, rfl⟩ := exists_ofFn (mem_words.1 hI)
    rw [← ofFn_snoc, ← ofFn_snoc, vec_ofFn]
    have := congrFun (congrFun (commute_partialProjection_letterIs (N := N) (r := j + 1)
      (n := 2 * j) (x := j) (by omega) (by omega) le_rfl d).eq (Fin.snoc g d)) (Fin.snoc g e)
    have hlast : ∀ a : Fin N, Fin.snoc (α := fun _ => Fin N) g a ⟨j, by omega⟩ = a := fun a =>
      Fin.snoc_last (α := fun _ => Fin N) a g
    simp only [letterIs, mul_diagonal, diagonal_mul, hlast] at this
    simpa [Ne.symm h] using this.symm

theorem partialClosure_projection (hN : 4 ≤ N) (d e : Fin N) :
    partialClosure (partialProjection N (j + 1) (2 * j + 1)) j [d] [e] =
      ((dimension (N : ℝ) (j + 1) / (N - 1) : ℝ) : ℂ) * ((if d = e then 1 else 0) - (N : ℂ)⁻¹) := by
  set B := partialProjection N (j + 1) (2 * j + 1) with hBdef
  have hnc : IsNoncrossing (2 * (j + 1)) (vec B) := isNoncrossing_vec_partialProjection (by omega)
  have hself := partialClosure_self hnc (trace_projection hN (j + 1))
  have hrow : ∑ e, partialClosure B j [d] [e] = 0 := by
    have hcut : IsCut (2 * (j + 1)) (vec B) := isCut_vec
      (fun i hi => generator_mul_partialProjection hN le_rfl hi)
      fun i hi => mul_generator_eq_zero (star_partialProjection _)
        (generator_mul_partialProjection hN le_rfl hi)
    simp only [partialClosure]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I hI => ?_
    have := hcut (2 * (j + 1)) (by omega) (by omega) (I ++ [d] ++ I.reverse)
      (by simp [mem_words.1 hI]; omega)
    have happend := cap_append (vec B) (I ++ [d]) I.reverse
    rw [lower_even] at this
    rw [show (I ++ [d]).length = j + 1 by simp [mem_words.1 hI], this] at happend
    rw [happend]
    simp
  have hoff : ∀ e, e ≠ d → ∀ e', e' ≠ d → partialClosure B j [d] [e'] = partialClosure B j [d] [e] :=
    fun e he e' he' => by
      simpa [Equiv.swap_apply_of_ne_of_ne he.symm he'.symm] using
        partialClosure_perm hnc (Equiv.swap e e') d e
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hN₁ : (N : ℂ) - 1 ≠ 0 := by
    have : ((N : ℝ) - 1 : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact_mod_cast this
  split_ifs with h
  · rw [← h, hself d]
    push_cast
    field_simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), hself d,
      Finset.sum_congr rfl fun e' he' => hoff e (Ne.symm h) e' (Finset.ne_of_mem_erase he'),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)] at hrow
    push_cast at hrow ⊢
    field_simp at hrow ⊢
    linear_combination hrow

end Closures

section Eigen

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : M.SpectralState x}
  {ι : A →ₗ[ℂ] H} {a : A}

namespace SpectralState.IsRepresentation

variable (hι : φ.IsRepresentation ι)

include hι

theorem map_character : ι M.character = (x : ℂ) • ι 1 := by
  have hpoly : M.IsPolynomial (M.character - (x : ℂ) • 1) :=
    isPolynomial_character.sub (isPolynomial_one.smul _)
  have h : ι (M.character - (x : ℂ) • 1) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hι.inner_eq _ _ hpoly hpoly, φ.eigen]
  rwa [map_sub, map_smul, sub_eq_zero] at h

theorem state_mul_character (ha : M.IsPolynomial a) : φ.φ (a * M.character) = x * φ.φ a := by
  have h₁ := hι.inner_eq _ _ ha.star isPolynomial_character
  have h₂ := hι.inner_eq _ _ ha.star isPolynomial_one
  rw [star_star] at h₁ h₂
  rw [← h₁, hι.map_character, inner_smul_right, h₂, mul_one]

theorem state_character_mul (ha : M.IsPolynomial a) : φ.φ (M.character * a) = x * φ.φ a := by
  have h₁ := hι.inner_eq _ _ isPolynomial_character ha
  have h₂ := hι.inner_eq _ _ isPolynomial_one ha
  rw [character_star] at h₁
  rw [star_one, one_mul] at h₂
  rw [← h₁, hι.map_character, inner_smul_left, h₂, Complex.conj_ofReal]

theorem map_mul_character (ha : M.IsPolynomial a) : ι (a * M.character) = (x : ℂ) • ι a := by
  set c := a * M.character - (x : ℂ) • a with hc
  have hpoly : M.IsPolynomial c := (ha.mul isPolynomial_character).sub (ha.smul _)
  have h : ι c = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hι.inner_eq _ _ hpoly hpoly]
    nth_rw 2 [hc]
    rw [mul_sub, map_sub, ← mul_assoc, hι.state_mul_character (hpoly.star.mul ha), mul_smul_comm,
      map_smul, smul_eq_mul, sub_self]
  rwa [hc, map_sub, map_smul, sub_eq_zero] at h

end SpectralState.IsRepresentation

variable (M x) in
noncomputable def centred (a : Fin N) : A := M.u a a - ((x / N : ℝ) : ℂ) • 1

theorem star_centred (a : Fin N) : star (centred M x a) = centred M x a := by
  simp only [centred, star_sub, star_u, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

theorem isPolynomial_centred (a : Fin N) : M.IsPolynomial (centred M x a) :=
  (isPolynomial_u a a).sub (isPolynomial_one.smul _)

theorem sum_centred (hN : N ≠ 0) : ∑ a, centred M x a = M.character - (x : ℂ) • 1 := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    character, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [mul_div_cancel₀ _ this]

theorem state_sum_centred_mul (hN : N ≠ 0) (hι : φ.IsRepresentation ι) (ha : M.IsPolynomial a) :
    φ.φ ((∑ b, centred M x b) * a) = 0 := by
  rw [sum_centred hN, sub_mul, map_sub, hι.state_character_mul ha, smul_mul_assoc, one_mul, map_smul,
    smul_eq_mul, sub_self]

theorem state_character (hι : φ.IsRepresentation ι) : φ.φ M.character = x := by
  simpa [φ.one] using hι.state_mul_character isPolynomial_one

theorem state_sum_centred_u (hι : φ.IsRepresentation ι) :
    ∑ a, φ.φ (centred M x a * M.u a a) = ((x * (1 - x / N) : ℝ) : ℂ) := by
  simp only [centred, sub_mul, M.idem, smul_mul_assoc, one_mul, map_sub, map_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum]
  rw [← character, state_character hι, smul_eq_mul]
  push_cast
  ring

theorem state_sum_centred_sq (hN : N ≠ 0) (hι : φ.IsRepresentation ι) :
    ∑ a, φ.φ (star (centred M x a) * centred M x a) = ((x * (1 - x / N) : ℝ) : ℂ) := by
  rw [← state_sum_centred_u hι, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h : ∀ a, φ.φ (star (centred M x a) * centred M x a) - φ.φ (centred M x a * M.u a a) =
      -((x / N : ℝ) : ℂ) * φ.φ (centred M x a) := fun a => by
    rw [star_centred]
    nth_rw 2 [centred]
    rw [mul_sub, map_sub, mul_smul_comm, map_smul, mul_one, smul_eq_mul]
    ring
  have := state_sum_centred_mul hN hι isPolynomial_one
  rw [mul_one, map_sum] at this
  rw [Finset.sum_congr rfl fun a _ => h a, ← Finset.mul_sum, this, mul_zero]

end Eigen

section Bounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : M.SpectralState x}
  {ι : A →ₗ[ℂ] H} {j s : ℕ} {c : Word N → H}

omit [InnerProductSpace ℂ H] in
theorem isKilled_prefix {q r : ℕ} (hq : q ≤ 2 * r - 1) {K : Word N}
    (hc : ∀ i < q, ∀ J, J.length + 1 = r + K.length → lower i c J = 0) :
    IsKilled q r fun I => c (I ++ K) := fun i hi I hI => by
  rw [← lower_append_right _ (by omega)]
  exact hc i hi _ (by simp; omega)

omit [InnerProductSpace ℂ H] in
theorem lower_middle {i : ℕ} (I X L : Word N) (hi : i < 2 * X.length + 1) :
    lower i (fun J => c (I ++ J ++ L)) X = lower (2 * I.length + i) c (I ++ X ++ L) := by
  rw [lower_append_right _ (by simp; omega), lower_append_left]

theorem dimension_pred_ne (hN : 4 ≤ N) : (N : ℂ) ≠ 0 ∧ (N : ℂ) - 1 ≠ 0 ∧ (N : ℂ) - 2 ≠ 0 := by
  have h : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : ((N : ℝ) - 1 : ℝ) ≠ 0 := by linarith
  have h₂ : ((N : ℝ) - 2 : ℝ) ≠ 0 := by linarith
  exact ⟨by exact_mod_cast (by omega : N ≠ 0), by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem norm_dot_right_odd_le (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hc : IsKilled (4 * j + 1) (2 * j + 1) c) :
    ‖dot (2 * j + 1) c (fun K => ι (M.right K))‖ ^ 2 ≤
      mass (2 * j + 1) c * (x * (1 - x / N) * endedDimension (N : ℝ) j) := by
  have hbound := norm_dot_right_le (j := j) (δ := 1) (ε := 0) hN φ hι (q := 2 * j) (by omega)
    (c := c) (fun K hK => isKilled_prefix (by omega) fun i hi J hJ => hc i (by omega) J (by omega))
    (g := fun D _ => M.right D - ((x / N : ℝ) : ℂ) • 1)
    (fun D _ => (isPolynomial_right D).sub (isPolynomial_one.smul _)) (fun I hI L hL => by
      rw [mem_words] at hI hL
      have hcap := hc (2 * j) (by omega) (I ++ L.reverse) (by simp; omega)
      rw [lower_even, ← hI, cap_append] at hcap
      simp only [sum_words_succ, sum_words_zero, List.append_nil, List.nil_append, sub_sub_cancel]
      rw [← sum_inner]
      simpa using congrArg (⟪·, ι (M.coeff L I * ((x / N : ℝ) : ℂ) • 1)⟫_ℂ) hcap)
  rw [show j + 1 + (0 + j) = 2 * j + 1 by ring] at hbound
  refine hbound.trans_eq ?_
  congr 1
  simp only [sum_words_succ, sum_words_zero, right_singleton, partialClosure_ended hN, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hsq := state_sum_centred_sq (by omega) hι
  simp only [centred] at hsq
  rw [← Finset.mul_sum, hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem sum_diagonal : ∑ a, M.u a a = M.character := rfl

theorem state_sum_special (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) (f : ℂ) (hf : star f = f) :
    ∑ e, ∑ d, ∑ d', ((if d = d' then 1 else 0) - (N : ℂ)⁻¹) *
      φ.φ (star (M.u e d - if d = e then f • 1 else 0) * (M.u e d' - if d' = e then f • 1 else 0)) =
        N - 2 * f * x + N * f ^ 2 - (1 - f) ^ 2 := by
  have hN₀ := (dimension_pred_ne hN).1
  have hstar : ∀ d e, star (M.u e d - if d = e then f • (1 : A) else 0) =
      M.u e d - if d = e then f • 1 else 0 := fun d e => by
    split_ifs <;> simp [star_u, hf]
  have hrow : ∀ e, ∑ d, (M.u e d - if d = e then f • (1 : A) else 0) = (1 - f) • 1 := fun e => by
    rw [Finset.sum_sub_distrib, M.row, Finset.sum_ite_eq', sub_smul, one_smul]
    simp
  have hsq : ∀ d e, (M.u e d - if d = e then f • (1 : A) else 0) *
      (M.u e d - if d = e then f • 1 else 0) =
        M.u e d + if d = e then f ^ 2 • 1 - (2 * f) • M.u e d else 0 := fun d e => by
    split_ifs
    · simp only [sub_mul, mul_sub, M.idem, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    · simp [M.idem]
  have hfirst : ∑ e, ∑ d, φ.φ (star (M.u e d - if d = e then f • (1 : A) else 0) *
      (M.u e d - if d = e then f • 1 else 0)) = N - 2 * f * x + N * f ^ 2 := by
    have hsum : ∑ e, ∑ d, (M.u e d + if d = e then f ^ 2 • (1 : A) - (2 * f) • M.u e d else 0) =
        (N : ℂ) • 1 + ((N * f ^ 2) • 1 - (2 * f) • M.character) := by
      simp only [Finset.sum_add_distrib, M.row, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_sub_distrib, ← Finset.smul_sum, sum_diagonal, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      module
    simp only [hstar, hsq, ← map_sum]
    rw [hsum, map_add, map_sub, map_smul, map_smul, map_smul, φ.one, state_character hι]
    simp only [smul_eq_mul]
    ring
  have hsecond : ∀ e, ∑ d, ∑ d', φ.φ (star (M.u e d - if d = e then f • (1 : A) else 0) *
      (M.u e d' - if d' = e then f • 1 else 0)) = (1 - f) ^ 2 := fun e => by
    simp only [hstar, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul, hrow]
    rw [smul_mul_smul_comm, map_smul, one_mul, φ.one, smul_eq_mul]
    ring
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, hfirst]
  rw [Finset.sum_congr rfl fun e _ => hsecond e]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem norm_dot_right_special_le (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hc : IsSplit (2 * j + 1) (2 * j + 1) c) :
    ‖dot (2 * j + 2) c (fun K => ι (M.right K))‖ ^ 2 ≤ mass (2 * j + 2) c *
      (dimension (N : ℝ) (j + 1) * (1 - ((x - 1) / (N - 1)) ^ 2)) := by
  obtain ⟨hN₀, hN₁, -⟩ := dimension_pred_ne hN
  set f : ℂ := (((x - 1) / (N - 1) : ℝ) : ℂ) with hf
  have hbound := norm_dot_right_le (j := j) (δ := 1) (ε := 1) hN φ hι (q := 2 * j + 1) (by omega)
    (c := c) (fun K hK => isKilled_prefix (by omega) fun i hi J hJ =>
      hc.side i (by omega) (by omega) J (by omega))
    (g := fun D E => M.right (D ++ E) - if D = E then f • 1 else 0)
    (fun D E => (isPolynomial_right _).sub (by
      split_ifs
      · exact isPolynomial_one.smul _
      · exact M.eval.range.zero_mem)) (fun I hI L hL => by
      rw [mem_words] at hI hL
      have hcap := hc.middle (2 * j) (by omega) (I ++ L.reverse) (by simp; omega)
      rw [lower_even, ← hI, cap_append] at hcap
      simp only [lower_odd, merge_append] at hcap
      simp only [sum_words_succ, sum_words_zero, sub_sub_cancel, List.cons.injEq, and_true]
      calc _ = ∑ d, ⟪c (I ++ d :: d :: L.reverse), ι (M.coeff L I * f • 1)⟫_ℂ :=
            Finset.sum_congr rfl fun d _ => by
              rw [Finset.sum_eq_single d (fun e _ he => by simp [he.symm]) (by simp)]
              simp
        _ = 0 := by rw [← sum_inner, hcap, inner_zero_left])
  rw [show j + 1 + (1 + j) = 2 * j + 2 by ring] at hbound
  refine hbound.trans_eq ?_
  congr 1
  simp only [sum_words_succ, sum_words_zero, List.cons_append, List.nil_append,
    partialClosure_projection hN, List.cons.injEq, and_true]
  have hright : ∀ d e, M.right [d, e] = M.u e d := fun d e => by
    simpa [right_nil] using right_ends (M := M) d e []
  simp only [hright, mul_assoc, ← Finset.mul_sum]
  rw [state_sum_special hN hι f (Complex.conj_ofReal _), hf, ← Complex.ofReal_re (_ * _)]
  congr 1
  push_cast
  field_simp
  ring

variable (M x) in
noncomputable def evenTerm (d e : Fin N) : A :=
  M.u e d - (((N - x) / (N * (N - 1)) : ℝ) : ℂ) • 1 +
      ((1 / (N - 2) : ℝ) : ℂ) • (centred M x d + centred M x e) -
    if d = e then (((x - 1) / (N - 1) : ℝ) : ℂ) • 1 + ((N / (N - 2) : ℝ) : ℂ) • centred M x d else 0

theorem star_evenTerm (d e : Fin N) : star (evenTerm M x d e) = evenTerm M x d e := by
  simp only [evenTerm, star_sub, star_add, star_smul, star_one, star_u, star_centred, apply_ite star,
    star_zero, Complex.star_def, Complex.conj_ofReal]

theorem isPolynomial_evenTerm (d e : Fin N) : M.IsPolynomial (evenTerm M x d e) := by
  refine (((isPolynomial_u e d).sub (isPolynomial_one.smul _)).add
    (((isPolynomial_centred d).add (isPolynomial_centred e)).smul _)).sub ?_
  split_ifs
  · exact (isPolynomial_one.smul _).add ((isPolynomial_centred d).smul _)
  · exact M.eval.range.zero_mem

theorem evenTerm_self (hN : 4 ≤ N) (d : Fin N) : evenTerm M x d d = 0 := by
  obtain ⟨hN₀, hN₁, hN₂⟩ := dimension_pred_ne hN
  rw [evenTerm, ite_eq_left rfl, centred]
  push_cast
  match_scalars <;> field_simp <;> ring

theorem sum_evenTerm_left (hN : 4 ≤ N) (e : Fin N) :
    ∑ d, evenTerm M x d e = ((1 / (N - 2) : ℝ) : ℂ) • ∑ a, centred M x a := by
  obtain ⟨hN₀, hN₁, hN₂⟩ := dimension_pred_ne hN
  simp only [evenTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, M.row, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  match_scalars <;> field_simp <;> ring

theorem sum_evenTerm_right (hN : 4 ≤ N) (d : Fin N) :
    ∑ e, evenTerm M x d e = ((1 / (N - 2) : ℝ) : ℂ) • ∑ a, centred M x a := by
  obtain ⟨hN₀, hN₁, hN₂⟩ := dimension_pred_ne hN
  simp only [evenTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, M.col, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  match_scalars <;> field_simp <;> ring

noncomputable def evenValue (N x : ℝ) : ℝ := (N - x) * ((N - 2) ^ 2 - x) / ((N - 1) * (N - 2))

theorem state_sum_evenTerm (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) :
    ∑ d, ∑ e, φ.φ (star (evenTerm M x d e) * evenTerm M x d e) = (evenValue N x : ℂ) := by
  obtain ⟨hN₀, hN₁, hN₂⟩ := dimension_pred_ne hN
  have hzero := fun (a : A) (ha : M.IsPolynomial a) =>
    state_sum_centred_mul (φ := φ) (by omega) hι ha
  have hleft : ∀ e (a : A), M.IsPolynomial a → ∑ d, φ.φ (evenTerm M x d e * a) = 0 :=
    fun e a ha => by
      rw [← map_sum, ← Finset.sum_mul, sum_evenTerm_left hN, smul_mul_assoc, map_smul, hzero a ha,
        smul_zero]
  have hright : ∀ d (a : A), M.IsPolynomial a → ∑ e, φ.φ (evenTerm M x d e * a) = 0 :=
    fun d a ha => by
      rw [← map_sum, ← Finset.sum_mul, sum_evenTerm_right hN, smul_mul_assoc, map_smul, hzero a ha,
        smul_zero]
  have hone := hzero 1 isPolynomial_one
  rw [mul_one, map_sum] at hone
  have hsquare : ∑ d, ∑ e, φ.φ (evenTerm M x d e * evenTerm M x d e) =
      ∑ d, ∑ e, φ.φ (evenTerm M x d e * M.u e d) := by
    let R : Fin N → A := fun d => (((N - x) / (N * (N - 1)) : ℝ) : ℂ) • 1 -
      ((1 / (N - 2) : ℝ) : ℂ) • centred M x d
    let R' : Fin N → A := fun e => -((1 / (N - 2) : ℝ) : ℂ) • centred M x e
    have hR : ∀ d, M.IsPolynomial (R d) := fun d =>
      (isPolynomial_one.smul _).sub ((isPolynomial_centred d).smul _)
    have hR' : ∀ e, M.IsPolynomial (R' e) := fun e => (isPolynomial_centred e).smul _
    have hterm : ∀ d e, φ.φ (evenTerm M x d e * evenTerm M x d e) =
        φ.φ (evenTerm M x d e * M.u e d) - φ.φ (evenTerm M x d e * R d) -
          φ.φ (evenTerm M x d e * R' e) := fun d e => by
      by_cases h : d = e
      · simp [h, evenTerm_self hN]
      · rw [← map_sub, ← map_sub, ← mul_sub, ← mul_sub]
        congr 2
        rw [evenTerm, ite_eq_right h]
        simp only [R, R']
        module
    simp only [hterm, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_zero fun d _ => hright d _ (hR d), Finset.sum_comm (f := fun d e =>
      φ.φ (evenTerm M x d e * R' e)), Finset.sum_eq_zero fun e _ => hleft e _ (hR' e), sub_zero,
      sub_zero]
  have hexpand : ∑ d, ∑ e, φ.φ (evenTerm M x d e * M.u e d) = (evenValue N x : ℂ) := by
    have hterm : ∀ d e, evenTerm M x d e * M.u e d =
        (1 - (((N - x) / (N * (N - 1)) : ℝ) : ℂ)) • M.u e d +
          ((1 / (N - 2) : ℝ) : ℂ) • (centred M x d * M.u e d + centred M x e * M.u e d) -
            if d = e then (((x - 1) / (N - 1) : ℝ) : ℂ) • M.u d d +
              ((N / (N - 2) : ℝ) : ℂ) • (centred M x d * M.u d d) else 0 := fun d e => by
      rw [evenTerm, sub_mul, add_mul, sub_mul, M.idem, smul_mul_assoc, smul_mul_assoc, one_mul,
        add_mul, ite_mul, zero_mul]
      congr 1
      · module
      · split_ifs with h
        · rw [h, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        · rfl
    have hu : ∑ d, ∑ e, φ.φ (M.u e d) = N := by
      simp [← map_sum, M.col, φ.one]
    have hq : ∑ d, ∑ e, φ.φ (centred M x d * M.u e d) = 0 := by
      simp only [← map_sum, ← Finset.mul_sum, M.col, mul_one]
      rw [map_sum, hone]
    have hq' : ∑ d, ∑ e, φ.φ (centred M x e * M.u e d) = 0 := by
      rw [Finset.sum_comm]
      simp only [← map_sum, ← Finset.mul_sum, M.row, mul_one]
      rw [map_sum, hone]
    have hdiag : ∑ a, φ.φ (M.u a a) = x := by rw [← map_sum, sum_diagonal, state_character hι]
    have hv := state_sum_centred_u hι
    simp only [hterm, map_sub, map_add, map_smul, smul_eq_mul, apply_ite φ.φ, map_zero,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum, hu, hq, hq', hdiag, hv, evenValue]
    push_cast
    field_simp
    ring
  simp only [star_evenTerm]
  rw [hsquare, hexpand]

theorem norm_dot_right_even_le (hN : 4 ≤ N) (hι : φ.IsRepresentation ι)
    (hc : IsKilled (4 * j + 3) (2 * j + 2) c) :
    ‖dot (2 * j + 2) c (fun K => ι (M.right K))‖ ^ 2 ≤
      mass (2 * j + 2) c * (dimension (N : ℝ) j * evenValue N x) := by
  let g : Word N → Word N → A := fun _ E => match E with
    | [d, e] => evenTerm M x d e
    | _ => 0
  have hg : ∀ D E, M.IsPolynomial (g D E) := fun D E => by
    rcases E with _ | ⟨d, _ | ⟨e, _ | ⟨_, E⟩⟩⟩
    · exact M.eval.range.zero_mem
    · exact M.eval.range.zero_mem
    · exact isPolynomial_evenTerm d e
    · exact M.eval.range.zero_mem
  have hright : ∀ d e, M.right [d, e] = M.u e d := fun d e => by
    simpa [right_nil] using right_ends (M := M) d e []
  have hbound := norm_dot_right_le (j := j) (δ := 0) (ε := 2) hN φ hι (q := 2 * j - 1) (by omega)
    (c := c) (fun K hK => isKilled_prefix (by omega) fun i hi J hJ => hc i (by omega) J (by omega))
    hg (fun I hI L hL => by
      rw [mem_words] at hI hL
      have hkill : ∀ i < 3, ∀ a, lower i (fun X => c (I ++ X ++ L.reverse)) [a] = 0 :=
        fun i hi a => by
          rw [lower_middle _ _ _ (by simpa using hi)]
          exact hc _ (by omega) _ (by simp; omega)
      have h₀ : ∀ e, ∑ d, c (I ++ [d, e] ++ L.reverse) = 0 := fun e => by
        simpa [lower] using hkill 0 (by omega) e
      have h₁ : ∀ d, c (I ++ [d, d] ++ L.reverse) = 0 := fun d => by
        simpa [lower] using hkill 1 (by omega) d
      have h₂ : ∀ d, ∑ e, c (I ++ [d, e] ++ L.reverse) = 0 := fun d => by
        simpa [lower] using hkill 2 (by omega) d
      simp only [sum_words_succ, sum_words_zero, List.nil_append, List.append_nil, hright, g]
      set y := M.coeff L I
      have hsplit : ∀ d e, ⟪c (I ++ [d, e] ++ L.reverse), ι (y * (M.u e d - evenTerm M x d e))⟫_ℂ =
          ⟪c (I ++ [d, e] ++ L.reverse), ι (y * (((N - x) / (N * (N - 1)) : ℝ) : ℂ) • 1) -
              ι (y * ((1 / (N - 2) : ℝ) : ℂ) • centred M x d)⟫_ℂ -
            ⟪c (I ++ [d, e] ++ L.reverse), ι (y * ((1 / (N - 2) : ℝ) : ℂ) • centred M x e)⟫_ℂ :=
        fun d e => by
          by_cases h : d = e
          · rw [← h, h₁ d]
            simp
          · rw [← inner_sub_right, ← map_sub, ← map_sub, ← mul_sub, ← mul_sub, evenTerm,
              ite_eq_right h]
            congr 3
            module
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hsplit h₀ h₂ ⊢
      simp only [hsplit, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun d e => ⟪c (I ++ d :: e :: L.reverse),
        ι (y * ((1 / (N - 2) : ℝ) : ℂ) • centred M x e)⟫_ℂ)]
      simp only [← sum_inner, h₀, h₂, inner_zero_left, Finset.sum_const_zero, sub_zero])
  rw [show j + 0 + (2 + j) = 2 * j + 2 by ring] at hbound
  refine hbound.trans_eq ?_
  congr 1
  simp only [sum_words_succ, sum_words_zero, g, ← Finset.mul_sum]
  have htrace : partialClosure (partialProjection N (j + 0) (2 * j - 1)) j [] [] =
      (dimension (N : ℝ) j : ℝ) := (partialClosure_nil (j := j) _).trans (trace_projection hN j)
  rw [htrace, state_sum_evenTerm hN hι, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem upperBound_odd (N x : ℝ) (j : ℕ) :
    upperBound N x (2 * j + 1) = x * (1 - x / N) * endedDimension N j := by
  rw [upperBound, ite_eq_right (by simp), show (2 * j + 1) / 2 = j by omega]

theorem upperBound_even (N x : ℝ) (j : ℕ) :
    upperBound N x (2 * j + 2) = dimension N j * evenValue N x := by
  rw [upperBound, ite_eq_left (by simp [parity_simps]), show (2 * j + 2) / 2 - 1 = j by omega,
    evenValue]

theorem isList_right (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) :
    IsList x (upperBound (N : ℝ) x) fun K => ι (M.right K) where
  side p hp i hi hip y hy := by
    obtain ⟨j, hj, F, hF⟩ := exists_raise_right (M := M) i hi hip (by omega)
    have hlower : ∀ K, K.length = p → lower i (fun K => ι (M.right K)) K =
        raise j (fun K => ι (F K)) K := fun K hK => by
      have h := congrArg ι (hF K hK)
      obtain ⟨z, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨t, rfl | rfl⟩ := j.even_or_odd' <;>
        simpa only [lower_even, lower_odd, raise_even, raise_odd, map_cap, map_merge, map_single,
          map_dup] using h
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [dot_congr (fun _ _ => rfl) hlower, ← star_dot, dot_raise (by omega), dot_congr
      (fun _ _ => rfl) (fun K hK => hy j hj K (by omega)), dot_eq_zero_right fun _ _ => rfl, star_zero]
  middle p hp I hI := by
    obtain ⟨j, rfl | rfl⟩ := p.even_or_odd'
    · have h := lower_right_even (M := M) (I := I.take j) (L := (I.drop j).reverse) (by simp; omega)
      rw [List.reverse_reverse, List.take_append_drop, show (I.take j).length = j by simp; omega,
        lower_even] at h
      rw [lower_even, ← map_cap, h, hι.map_mul_character (isPolynomial_right I), eigenvalue,
        ite_eq_left (by omega)]
    · have h := lower_right_odd (M := M) (I := I.take j) (L := (I.drop (j + 1)).reverse)
        (by simp; omega) I[j]
      rw [List.reverse_reverse, List.getElem_cons_drop, List.take_append_drop,
        show (I.take j).length = j by simp; omega, lower_odd] at h
      rw [lower_odd, ← map_merge, h, eigenvalue, ite_eq_right (by omega), Complex.ofReal_one,
        one_smul]
  nonneg s hs := by
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨j, rfl | rfl⟩ := s.even_or_odd'
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, upperBound_even]
      refine mul_nonneg (dimension_pos hN' j).le ?_
      have := Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) => Finset.sum_nonneg
        fun e (_ : e ∈ Finset.univ) => φ.nonneg_of_isPolynomial (isPolynomial_evenTerm (x := x) d e)
      rw [state_sum_evenTerm hN hι] at this
      exact_mod_cast this
    · rw [upperBound_odd]
      refine mul_nonneg ?_ (endedDimension_pos hN' j).le
      have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
        φ.nonneg_of_isPolynomial (isPolynomial_centred (x := x) a)
      rw [state_sum_centred_sq (by omega) hι] at this
      exact_mod_cast this
  bound s hs c hc := by
    obtain ⟨j, rfl | rfl⟩ := s.even_or_odd'
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by ring] at hc ⊢
      rw [upperBound_even]
      exact norm_dot_right_even_le hN hι (by convert hc using 1; omega)
    · rw [upperBound_odd]
      exact norm_dot_right_odd_le hN hι (by convert hc using 1; omega)

end Bounds

end MagicUnitary

end MaxQSub.General
