import MaxQSub.General.Lists
import MaxQSub.General.Peel

namespace MaxQSub.General

open scoped InnerProductSpace
open Matrix

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {x : ℝ}
  {b y : Word N → H} {m n q s : ℕ}

structure IsTower (x : ℝ) (b : Word N → H) : Prop where
  unit : ‖b []‖ = 1
  single : mass 1 b = x
  below : ∀ p, ∀ i < p, ∀ I, I.length = p → lower i b I = raise (2 * p - 2 - i) b I
  above : ∀ p, ∀ i < 2 * p + 1, p < i → ∀ I, I.length = p → lower i b I = raise (2 * p - i) b I
  middle : ∀ p I, I.length = p → lower p b I = (eigenvalue x p : ℂ) • b I
  ends : ∀ i k K L, K.length = L.length →
    ∑ j, ⟪b (i :: (K ++ [j])), b (k :: (L ++ [j]))⟫_ℂ = if i = k then ⟪b K, b L⟫_ℂ else 0

noncomputable def height (s : ℕ) (b : Word N → H) : ℝ := mass s (strip (2 * s - 1) b)

theorem isKilled_ladderFill (hN : 4 ≤ N) (hy : IsKilled (n - 1) m y) (hn : n < 2 * m + 1) :
    IsKilled n (m + 1) (ladderFill n y) := fun i hi I hI => by
  rw [lower_fill hN hy hn (by omega) (by omega), ite_eq_right (by omega)]

theorem norm_dot_le_height (hy : IsKilled (2 * s - 1) s y) (b : Word N → H) :
    ‖dot s y b‖ ^ 2 ≤ mass s y * height s b := by
  rw [← dot_strip hy le_rfl]
  exact norm_dot_le _ _ _

section FirstLetter

variable {r : ℕ}

theorem generator_mul_eq_zero {A : LetterMatrix N r} {i : ℕ} (hi : i < 2 * r - 1)
    (h : ∀ L, L.length + 1 = 2 * r → lower i (vec A) L = 0) : generator N r i * A = 0 := by
  ext g k
  have := (lower_eq_zero_iff hi fun I => vec A (I ++ (List.ofFn k).reverse)).1 fun I hI => by
    rw [← lower_append_right _ (by omega)]
    exact h _ (by simp; omega)
  simpa [Matrix.mulVec, dotProduct, vec_ofFn, Matrix.mul_apply] using congrFun this g

theorem eq_smul_partialProjection (hN : 4 ≤ N) {B : LetterMatrix N r}
    (hfree : IsNoncrossing (2 * r) (vec B)) (hstar : star B = B)
    (hkill : ∀ i < 2 * r - 1, generator N r i * B = 0) :
    B = (trace B / ((dimension (N : ℝ) r : ℝ) : ℂ)) • partialProjection N r (2 * r - 1) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨β, hβ⟩ := hfree.conj.exists_pair_eq_closure
  have key : ∀ X : LetterMatrix N r, star X = X → (∀ i < 2 * r - 1, generator N r i * X = 0) →
      trace (X * B) = β * trace X := fun X hX hkill => by
    rw [trace_mul_eq_pair (Z := fun I => star (vec B I)) fun g h => by
        simpa [vec_ofFn] using congrFun (congrFun hstar h) g,
      hβ _ (isCut_vec hkill fun i hi => mul_generator_eq_zero hX (hkill i hi)), closure_vec]
  have hproj := star_partialProjection (N := N) (r := r) (2 * r - 1)
  rw [← trace_projection hN]
  exact eq_smul_of_trace hproj hstar (partialProjection_mul_self hN le_rfl)
    (partialProjection_mul hkill)
    (by rw [trace_projection hN]; exact_mod_cast (dimension_pos hN' r).ne')
    (key _ hproj fun i hi => generator_mul_partialProjection hN le_rfl hi) (key _ hstar hkill)

def firstTrace (B : LetterMatrix N (r + 1)) : LetterMatrix N r :=
  of fun g h => ∑ a, B (Fin.cons a g) (Fin.cons a h)

theorem vec_firstTrace_append (B : LetterMatrix N (r + 1)) {I K : Word N} (hI : I.length = r)
    (hK : K.length = r) :
    vec (firstTrace B) (I ++ K.reverse) = ∑ a, vec B (a :: I ++ (a :: K).reverse) := by
  obtain ⟨g, rfl⟩ := exists_ofFn hI
  obtain ⟨h, rfl⟩ := exists_ofFn hK
  rw [vec_ofFn]
  simp only [firstTrace, of_apply, ← vec_ofFn B, List.ofFn_cons]

theorem vec_firstTrace (B : LetterMatrix N (r + 1)) {L : Word N} (hL : L.length = 2 * r) :
    vec (firstTrace B) L = lower 0 (closeEnds (vec B)) L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  rw [vec_firstTrace_append B (by simp) (by simp), show 0 = 2 * 0 by rfl, lower_even, cap_zero]
  exact Finset.sum_congr rfl fun a _ => by rw [closeEnds_cons]; simp

theorem trace_firstTrace (B : LetterMatrix N (r + 1)) : trace (firstTrace B) = trace B := by
  rw [← closure_vec, ← closure_vec, closure_two_mul, closure_two_mul, sum_words_succ,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun I hI =>
    vec_firstTrace_append B (mem_words.1 hI) (mem_words.1 hI)

theorem firstTrace_projection (hN : 4 ≤ N) (r : ℕ) :
    firstTrace (partialProjection N (r + 1) (2 * (r + 1) - 1)) =
      ((dimension (N : ℝ) (r + 1) / dimension (N : ℝ) r : ℝ) : ℂ) •
        partialProjection N r (2 * r - 1) := by
  set P := partialProjection N (r + 1) (2 * (r + 1) - 1) with hP
  have hstar : star P = P := star_partialProjection _
  have hkill : ∀ i < 2 * (r + 1) - 1, generator N (r + 1) i * P = 0 := fun i hi =>
    generator_mul_partialProjection hN le_rfl hi
  have hvec : IsNoncrossing (2 * (r + 1)) (vec P) := isNoncrossing_vec_partialProjection le_rfl
  have := eq_smul_partialProjection hN (B := firstTrace P)
    (((hvec.closeEnds (n := 2 * r + 1) (by omega)).lower (by omega)).congr fun L hL => vec_firstTrace P hL)
    (by
      ext g h
      simp only [star_apply, firstTrace, of_apply, star_sum]
      exact Finset.sum_congr rfl fun a _ => congrFun (congrFun hstar _) _)
    fun i hi => generator_mul_eq_zero hi fun L hL => by
      rw [lower_congr (m := 2 * r - 1) (by omega) (fun J hJ => vec_firstTrace P (by omega))
        (by omega), ← lower_lower (Nat.zero_le i), show 0 = 2 * 0 by rfl, lower_even, cap_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [lower_closeEnds _ (by omega) _ (by omega)]
      exact lower_vec (by omega) (hkill _ (by omega)) (by simp; omega)
  rwa [trace_firstTrace, hP, trace_projection hN, ← Complex.ofReal_div] at this

end FirstLetter

open _root_.MaxQSub.General.MagicUnitary in
theorem height_eq_matrixForm (hN : 4 ≤ N) (s : ℕ) (b : Word N → H) :
    (height s b : ℂ) = matrixForm (partialProjection N s (2 * s - 1)) b := by
  have hkill := fun i hi => generator_mul_partialProjection (N := N) (r := s) hN
    (n := 2 * s - 1) (i := i) le_rfl hi
  have : mass s (project s b) = height s b := by
    rw [height]
    refine mass_congr fun I hI => ?_
    have := eq_smul_of_dot (β := 1) (isKilled_transform le_rfl hkill b)
      (isKilled_strip hN b le_rfl) (fun y hy => ?_) hI
    · rwa [one_smul] at this
    · rw [one_mul, dot_strip hy le_rfl, dot_transform_right (star_partialProjection _)]
      exact dot_congr (fun I hI => transform_of_isKilled le_rfl hy hI) fun _ _ => rfl
  rw [(matrixForm_projection hN b).1, this]

theorem strip_append (b : Word N → H) (K : Word N) : ∀ {n : ℕ} {I : Word N}, n ≤ 2 * I.length - 1 →
    strip n b (I ++ K) = strip n (fun J => b (J ++ K)) I := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro I hn
    obtain ⟨m, hm⟩ : ∃ m, I.length = m + 1 := ⟨I.length - 1, by omega⟩
    simp only [strip, peel, ladderFill, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]
    rw [ih (by omega)]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [raise_prefix _ (by omega)]
    congr 1
    refine raise_congr i (fun J hJ => ?_) hm
    rw [lower_append_right _ (by omega)]
    exact lower_congr (m := J.length) (by omega) (fun L hL => ih (by omega)) rfl

namespace IsTower

theorem dot_lower (hb : IsTower x b) (hy : IsKilled (2 * m - 1) m y) (hn : n < 2 * m + 1) :
    dot m y (lower n b) = if n = m then (eigenvalue x m : ℂ) * dot m y b else 0 := by
  have vanish : ∀ i < 2 * m - 1, dot m y (raise i b) = 0 := fun i hi => by
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [dot_raise_right (by omega), ← star_dot, dot_eq_zero_right fun I hI => hy i hi I (by omega),
      star_zero]
  split_ifs with h
  · subst h
    rw [← dot_smul_right]
    exact dot_congr (fun _ _ => rfl) (hb.middle n)
  · rcases Nat.lt_or_ge n m with h' | h'
    · rw [dot_congr (fun _ _ => rfl) (hb.below m n h'), vanish _ (by omega)]
    · rw [dot_congr (fun _ _ => rfl) (hb.above m n hn (by omega)), vanish _ (by omega)]

theorem dot_lower_strip (hN : 4 ≤ N) (hb : IsTower x b) (hy : IsKilled (2 * m - 1) m y) (hm : m ≤ n)
    (hn : n < 2 * m + 1) : dot m y (lower n (strip n b)) =
      ((ladder N m / ladder N n * eigenvalue x m : ℝ) : ℂ) * dot m y b := by
  have hy' : IsKilled (n - 1) m y := fun i hi => hy i (by omega)
  rw [← dot_fill_of_killed hN hn (isKilled_strip hN b (by omega)),
    dot_strip (isKilled_ladderFill hN hy' hn) (by omega), dot_fill hn, Finset.sum_eq_single m]
  · rw [hb.dot_lower hy (by omega), ite_eq_left rfl]
    push_cast
    ring
  · intro i hi hne
    rw [hb.dot_lower hy (by have := Finset.mem_range.1 hi; omega), ite_eq_right hne, mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

theorem mass_eq_height (hN : 4 ≤ N) {c : Word N → H} (hc : IsKilled (2 * s - 1) s c) {β : ℝ}
    (h : ∀ y : Word N → H, IsKilled (2 * s - 1) s y → dot s y c = β * dot s y b) :
    mass s c = β ^ 2 * height s b := by
  rw [height, ← mass_smul]
  refine mass_congr fun I hI => eq_smul_of_dot hc (isKilled_strip hN b le_rfl) (fun y hy => ?_) hI
  rw [h y hy, dot_strip hy le_rfl]

theorem mass_lower_top (hN : 4 ≤ N) (hb : IsTower x b) (m : ℕ) :
    mass m (lower (2 * m) (strip (2 * m) b)) =
      (ladder N m / ladder N (2 * m) * eigenvalue x m) ^ 2 * height m b :=
  mass_eq_height hN (isKilled_lower (isKilled_strip hN b (by omega)) (by omega)) fun _ hy =>
    hb.dot_lower_strip hN hy (by omega) (by omega)

noncomputable def secondFactor (N : ℕ) (x : ℝ) (q : ℕ) : ℝ :=
  ladder N (q + 1) * ladder N q / (ladder N (2 * q + 1) * ladder N (2 * q)) * x -
    ladder N 0 / ladder N (2 * q)

theorem dot_lower_lower_strip (hN : 4 ≤ N) (hb : IsTower x b) (hy : IsKilled (2 * q - 1) q y) :
    dot q y (lower (2 * q) (lower (2 * q + 1) (strip (2 * q + 1) b))) =
      (secondFactor N x q : ℂ) * dot q y b := by
  have hX := isKilled_strip hN (s := q + 2) (n := 2 * q + 1) b (by omega)
  have hU : IsKilled (2 * q) (q + 1) (lower (2 * q + 1) (strip (2 * q + 1) b)) :=
    isKilled_lower hX (by omega)
  have hfill := isKilled_ladderFill hN hy (n := 2 * q) (by omega)
  have hl := ladder_ne_zero hN (2 * q)
  have hl' := ladder_ne_zero hN (2 * q + 1)
  have hmiddle : dot (q + 1) (ladderFill (2 * q) y) b =
      ((ladder N q / ladder N (2 * q) * eigenvalue x q : ℝ) : ℂ) * dot q y b := by
    rw [← hb.dot_lower_strip hN hy (n := 2 * q) (by omega) (by omega),
      ← dot_fill_of_killed hN (by omega) (isKilled_strip hN b (by omega)), dot_strip hfill (by omega)]
  have hfirst : dot (q + 1) (ladderFill (2 * q) y) (raise (2 * q) b) =
      ((stepFactor N (2 * q))⁻¹ : ℂ) * dot q y b := by
    rw [dot_raise_right (by omega), dot_congr (c' := (((stepFactor N (2 * q))⁻¹ : ℝ) : ℂ) • y)
      (fun I hI => by rw [lower_fill hN hy (by omega) le_rfl hI, ite_eq_left rfl]; simp)
      fun _ _ => rfl, dot_smul_left]
    simp
  have hother : ∀ k < 2 * q, dot (q + 1) (ladderFill (2 * q) y) (raise k b) = 0 := fun k hk => by
    rw [dot_raise_right (by omega), ← star_dot,
      dot_eq_zero_right fun I hI => hfill k hk I (by omega), star_zero]
  rw [← dot_fill_of_killed hN (by omega) hU, ← dot_fill_of_killed hN (by omega) hX,
    dot_strip (isKilled_ladderFill hN hfill (by omega)) (by omega), dot_fill (by omega),
    ← Finset.sum_subset (s₁ := {0, q + 1})]
  · rw [Finset.sum_pair (by omega),
      dot_congr (fun _ _ => rfl) (hb.below (q + 1) 0 (by omega)),
      show 2 * (q + 1) - 2 - 0 = 2 * q by omega, hfirst,
      dot_congr (b' := (eigenvalue x (q + 1) : ℂ) • b) (fun _ _ => rfl) (hb.middle (q + 1)),
      dot_smul_right, hmiddle, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul]
    congr 1
    have hx : eigenvalue x (q + 1) * eigenvalue x q = x := by
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [eigenvalue, h, Nat.add_mod]
    have : ladder N 0 / ladder N (2 * q + 1) * (stepFactor N (2 * q))⁻¹ +
        ladder N (q + 1) / ladder N (2 * q + 1) * eigenvalue x (q + 1) *
          (ladder N q / ladder N (2 * q) * eigenvalue x q) = secondFactor N x q := by
      rw [secondFactor, stepFactor]
      conv_rhs => rw [← hx]
      field_simp
      ring
    exact_mod_cast congrArg Complex.ofReal this
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i hi hne
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range, not_or] at hi hne
    rcases Nat.lt_or_ge i (q + 1) with h | h
    · rw [dot_congr (fun _ _ => rfl) (hb.below (q + 1) i h), hother _ (by omega), mul_zero]
    · rw [dot_congr (fun _ _ => rfl) (hb.above (q + 1) i (by omega) (by omega)),
        hother _ (by omega), mul_zero]

theorem mass_lower_penultimate (hN : 4 ≤ N) (hb : IsTower x b) (q : ℕ) :
    mass (q + 1) (lower (2 * q + 1) (strip (2 * q + 1) b)) =
      (ladder N (q + 1) / ladder N (2 * q + 1) * eigenvalue x (q + 1)) ^ 2 * height (q + 1) b +
        stepFactor N (2 * q) * (secondFactor N x q ^ 2 * height q b) := by
  have hX := isKilled_strip hN (s := q + 2) (n := 2 * q + 1) b (by omega)
  have hU : IsKilled (2 * q) (q + 1) (lower (2 * q + 1) (strip (2 * q + 1) b)) :=
    isKilled_lower hX (by omega)
  have hpeel := mass_peel hN hU (by omega)
  rw [mass_eq_height (s := q + 1) (b := b) hN (isKilled_peel (n := 2 * q) hN hU (by omega)) fun y hy => by
      rw [dot_peel (n := 2 * q) (by omega) hy, hb.dot_lower_strip hN hy (by omega) (by omega)],
    mass_eq_height (s := q) (b := b) hN (isKilled_lower hU (by omega)) fun y hy =>
      hb.dot_lower_lower_strip hN hy] at hpeel
  linarith

open _root_.MaxQSub.General.MagicUnitary in
theorem mass_strip_full_letter (hN : 4 ≤ N) (hb : IsTower x b) (q : ℕ) :
    mass (q + 2) (strip (2 * q + 1) b) =
      dimension (N : ℝ) (q + 1) / dimension (N : ℝ) q * height q b := by
  have hsplit : mass (q + 2) (strip (2 * q + 1) b) =
      ∑ j, height (q + 1) fun K => b (K ++ [j]) := by
    rw [mass, sum_words_snoc, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun K hK => ?_
    rw [strip_append b [j] (by rw [mem_words.1 hK]; omega)]
    rfl
  suffices h : (mass (q + 2) (strip (2 * q + 1) b) : ℂ) =
      ((dimension (N : ℝ) (q + 1) / dimension (N : ℝ) q : ℝ) : ℂ) * height q b by
    exact_mod_cast h
  rw [hsplit, Complex.ofReal_sum]
  simp only [height_eq_matrixForm hN]
  have hsmul : ∀ c : ℂ, c * matrixForm (partialProjection N q (2 * q - 1)) b =
      matrixForm (c • partialProjection N q (2 * q - 1)) b := fun c => by
    simp [matrixForm, Finset.mul_sum, mul_assoc]
  rw [hsmul, ← firstTrace_projection hN]
  set P := partialProjection N (q + 1) (2 * (q + 1) - 1)
  simp only [matrixForm_eq_sum_words, sum_words_succ]
  have hends : ∀ a c, ∀ I ∈ words N q, ∀ K ∈ words N q,
      ∑ j, vec P (a :: I ++ (c :: K).reverse) * ⟪b (a :: I ++ [j]), b (c :: K ++ [j])⟫_ℂ =
        if a = c then vec P (a :: I ++ (c :: K).reverse) * ⟪b I, b K⟫_ℂ else 0 :=
    fun a c I hI K hK => by
      rw [← Finset.mul_sum]
      have := hb.ends a c I K ((mem_words.1 hI).trans (mem_words.1 hK).symm)
      simp only [List.cons_append] at this ⊢
      rw [this, mul_ite, mul_zero]
  calc _ = ∑ a, ∑ I ∈ words N q, ∑ c, ∑ K ∈ words N q, ∑ j,
        vec P (a :: I ++ (c :: K).reverse) * ⟪b (a :: I ++ [j]), b (c :: K ++ [j])⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ I ∈ words N q, ∑ K ∈ words N q, vec P (a :: I ++ (a :: K).reverse) * ⟪b I, b K⟫_ℂ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I hI => ?_
        rw [Finset.sum_eq_single a]
        · exact Finset.sum_congr rfl fun K hK => by rw [hends a a I hI K hK, ite_eq_left rfl]
        · exact fun c _ hc => Finset.sum_eq_zero fun K hK => by
            rw [hends a c I hI K hK, ite_eq_right hc.symm]
        · simp
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K hK => ?_
        rw [vec_firstTrace_append P (mem_words.1 hI) (mem_words.1 hK), Finset.sum_mul]

theorem height_succ_succ (hN : 4 ≤ N) (hb : IsTower x b) (q : ℕ) : height (q + 2) b =
    dimension (N : ℝ) (q + 1) / dimension (N : ℝ) q * height q b -
      stepFactor N (2 * q + 1) *
        ((ladder N (q + 1) / ladder N (2 * q + 1) * eigenvalue x (q + 1)) ^ 2 * height (q + 1) b +
          stepFactor N (2 * q) * (secondFactor N x q ^ 2 * height q b)) -
      stepFactor N (2 * q + 2) *
        ((ladder N (q + 1) / ladder N (2 * q + 2) * eigenvalue x (q + 1)) ^ 2 *
          height (q + 1) b) := by
  have h₁ := mass_peel (m := q + 1) (n := 2 * q + 1) hN
    (isKilled_strip hN (s := q + 2) b (by omega)) (by omega)
  have h₂ := mass_peel (m := q + 1) (n := 2 * q + 2) hN
    (isKilled_strip hN (s := q + 2) b (by omega)) (by omega)
  rw [hb.mass_lower_penultimate hN, hb.mass_strip_full_letter hN] at h₁
  have h₃ := hb.mass_lower_top hN (q + 1)
  rw [show 2 * (q + 1) = 2 * q + 2 by ring] at h₃
  rw [h₃] at h₂
  rw [height, show 2 * (q + 2) - 1 = 2 * q + 2 + 1 by omega, strip, h₂, strip, h₁]

end IsTower

section ClosedForm

theorem dimension_square_add (y : ℝ) (i : ℕ) : dimension y i ^ 2 + y * endedDimension y i ^ 2 -
    y * dimension y i * endedDimension y i = 1 := by
  induction i with
  | zero => simp [dimension, endedDimension]
  | succ i ih =>
    have h₁ := dimension_eq_mul_sub y i
    have h₂ := dimension_eq_add y i
    rw [show endedDimension y (i + 1) = dimension y (i + 1) - endedDimension y i by linarith, h₁]
    linear_combination ih

theorem dimension_double (y : ℝ) (i : ℕ) :
    dimension y (2 * i) = dimension y i ^ 2 - y * (dimension y i - endedDimension y i) ^ 2 ∧
      endedDimension y (2 * i) = dimension y i * (2 * endedDimension y i - dimension y i) := by
  induction i with
  | zero => simp [dimension, endedDimension]; norm_num
  | succ i ih =>
    have step := fun n => And.intro (dimension_eq_mul_sub y n) (dimension_eq_add y n)
    obtain ⟨h₁, h₂⟩ := step i
    obtain ⟨h₃, h₄⟩ := step (2 * i)
    obtain ⟨h₅, h₆⟩ := step (2 * i + 1)
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
    rw [ih.1, ih.2] at h₃
    rw [ih.2, h₃] at h₄
    have h₇ : endedDimension y (2 * i + 1) = endedDimension y i * (y * endedDimension y i - 2 * dimension y i) := by
      linarith
    rw [h₇, h₃] at h₅
    rw [h₇, h₅] at h₆
    have h₈ : endedDimension y (i + 1) = y * endedDimension y i - dimension y i - endedDimension y i := by
      linarith
    rw [h₅, h₈, h₁]
    constructor
    · ring
    · linear_combination -h₆

theorem dimension_double_succ (y : ℝ) (i : ℕ) :
    dimension y (2 * i + 1) = y * endedDimension y i ^ 2 - dimension y i ^ 2 ∧
      endedDimension y (2 * i + 1) =
        endedDimension y i * (y * endedDimension y i - 2 * dimension y i) := by
  have h₁ := dimension_eq_mul_sub y (2 * i)
  have h₂ := dimension_eq_add y (2 * i)
  rw [(dimension_double y i).1, (dimension_double y i).2] at h₁
  rw [(dimension_double y i).2, h₁] at h₂
  constructor
  · rw [h₁]; ring
  · linear_combination -h₂

noncomputable def heightRatio (y x : ℝ) (s : ℕ) : ℝ :=
  if Even s then y * (endedDimension y (s - 1) ^ 2 - x * endedDimension y (s / 2 - 1) ^ 2) /
    (x * endedDimension y (s - 1) * dimension y (s - 1))
  else x * (y * endedDimension y (s - 1) ^ 2 - x * dimension y (s / 2) ^ 2) /
    (y * endedDimension y (s - 1) * dimension y (s - 1))

theorem heightRatio_even (y x : ℝ) (i : ℕ) : heightRatio y x (2 * i + 2) =
    y * (endedDimension y (2 * i + 1) ^ 2 - x * endedDimension y i ^ 2) /
      (x * endedDimension y (2 * i + 1) * dimension y (2 * i + 1)) := by
  simp [heightRatio, parity_simps]

theorem heightRatio_odd (y x : ℝ) (i : ℕ) : heightRatio y x (2 * i + 1) =
    x * (y * endedDimension y (2 * i) ^ 2 - x * dimension y i ^ 2) /
      (y * endedDimension y (2 * i) * dimension y (2 * i)) := by
  simp [heightRatio, show (2 * i + 1) / 2 = i by omega]

theorem heightRatio_step_even {y x d e p p' D D' : ℝ} (hy : y ≠ 0) (hx : x ≠ 0) (hd : d ≠ 0)
    (hp : p ≠ 0) (hp' : p' ≠ 0) (hD : D ≠ 0) (hD' : D' ≠ 0) (h₁ : y * e * p - d * p' = 2) (h₂ : D' ^ 2 = 1 + y * d * e * p * p') {R : ℝ}
    (hR : R = x * (y * (d * p) ^ 2 - x * d ^ 2) / (y * (d * p) * D)) :
    D' / D - y * (d * p) / D' * ((e / (d * p)) ^ 2 * R +
        D / (y * (d * p)) * ((e * d * x / (d * p) - 1) / D) ^ 2) -
      D' / (y * (e * p')) * ((y * e / D') ^ 2 * R) =
        R * (y * ((e * p') ^ 2 - x * e ^ 2) / (x * (e * p') * D')) := by
  subst hR
  field_simp
  linear_combination p ^ 2 * p' * h₂ - e * p * p' * x * h₁

theorem heightRatio_step_odd {y x d e p p' D D' : ℝ} (hy : y ≠ 0) (hx : x ≠ 0) (he : e ≠ 0)
    (hp : p ≠ 0) (hp' : p' ≠ 0) (hD : D ≠ 0) (hD' : D' ≠ 0) (h₁ : d * p - y * e * p' = 2) (h₂ : D' ^ 2 = 1 + y * d * e * p * p') {R : ℝ}
    (hR : R = y * ((e * p) ^ 2 - x * e ^ 2) / (x * (e * p) * D)) :
    D' / D - y * (e * p) / D' * ((d * x / (y * (e * p))) ^ 2 * R +
        D / (y * (e * p)) * ((e * d * x / (e * p) - 1) / D) ^ 2) -
      D' / (y * (d * p')) * ((d * x / D') ^ 2 * R) =
        R * (x * (y * (d * p') ^ 2 - x * d ^ 2) / (y * (d * p') * D')) := by
  subst hR
  field_simp
  linear_combination p ^ 2 * p' * h₂ - d * p * p' * x * h₁

noncomputable def exactBound (y x : ℝ) : ℕ → ℝ
  | 0 => 1
  | s + 1 => exactBound y x s * heightRatio y x (s + 1)

end ClosedForm

section Lists

open Function _root_.MaxQSub.General.MagicUnitary

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {φ : M.SpectralState x} {ι : A →ₗ[ℂ] H}

theorem right_eq_wrap {J : Word N} (hJ : 2 ≤ J.length) : M.right J = M.wrap M.right J := by
  obtain ⟨i, P, j, rfl⟩ := MagicUnitary.exists_ends hJ
  rw [wrap_ends, right_ends]

theorem lower_right_ends {i : ℕ} (a b : Fin N) {L : Word N} (hL : 1 ≤ L.length)
    (hi : i < 2 * L.length + 1) :
    lower (i + 2) M.right (a :: (L ++ [b])) = M.u b a * lower i M.right L := by
  rw [← lower_wrap _ _ _ hi]
  exact lower_congr (m := L.length + 2) (by omega) (fun J hJ => right_eq_wrap (by omega)) (by simp)

theorem raise_right_ends {i : ℕ} (a b : Fin N) {L : Word N} (hi : i + 1 < 2 * L.length) :
    raise (i + 2) M.right (a :: (L ++ [b])) = M.u b a * raise i M.right L := by
  rw [← raise_wrap _ _ _ hi]
  exact raise_congr (n := L.length + 1) _ (fun J hJ => right_eq_wrap (by omega)) (by simp)

theorem lower_right_below {p : ℕ} : ∀ i < p, ∀ K : Word N, K.length = p →
    lower i M.right K = raise (2 * p - 2 - i) M.right K := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro i hi K hK
    obtain _ | _ | i := i
    · obtain ⟨L, b, rfl⟩ := List.eq_nil_or_concat' K |>.resolve_left (by rintro rfl; simp at hK; omega)
      have := single_append M.right L [] b
      simp only [List.length_append, List.length_singleton] at hK
      rw [show 2 * p - 2 - 0 = 2 * L.length by omega, raise_even, this, show 0 = 2 * 0 by rfl,
        lower_even, cap_zero]
      simp only [right_ends, ← Finset.sum_mul, M.row, one_mul, List.append_nil]
    · obtain ⟨a, L, b, rfl⟩ := MagicUnitary.exists_ends (K := K) (by omega)
      simp only [List.length_cons, List.length_append, List.length_nil] at hK
      rw [show 2 * p - 2 - (0 + 1) = 2 * L.length + 1 by omega, raise_odd, ← u_mul_right_cons,
        show 0 + 1 = 2 * 0 + 1 by rfl, lower_odd, merge_zero, ← List.cons_append, right_ends]
    · obtain ⟨a, L, b, rfl⟩ := MagicUnitary.exists_ends (K := K) (by omega)
      simp only [List.length_cons, List.length_append, List.length_nil] at hK
      rw [lower_right_ends a b (by omega) (by omega), ih (p - 2) (by omega) i (by omega) L (by omega),
        show 2 * p - 2 - (i + 1 + 1) = 2 * (p - 2) - 2 - i + 2 by omega,
        raise_right_ends a b (by omega)]

theorem lower_right_above {p : ℕ} : ∀ i < 2 * p + 1, p < i → ∀ K : Word N, K.length = p →
    lower i M.right K = raise (2 * p - i) M.right K := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro i hi hip K hK
    by_cases hlast : i = 2 * p
    · obtain ⟨a, K, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < K.length)
      have := cap_append M.right (a :: K) []
      rw [hK, List.append_nil] at this
      rw [hlast, Nat.sub_self, show 0 = 2 * 0 by rfl, raise_even, single_zero, lower_even, this]
      simp only [List.cons_append, right_ends, ← Finset.sum_mul, M.col, one_mul]
    by_cases hpen : i = 2 * p - 1
    · obtain ⟨a, L, b, rfl⟩ := MagicUnitary.exists_ends (K := K) (by omega)
      have := merge_append M.right (a :: L) [] b
      rw [hpen, show 2 * p - 1 = 2 * (a :: L).length + 1 by simp at hK ⊢; omega, lower_odd,
        ← List.cons_append, this,
        show 2 * p - (2 * (a :: L).length + 1) = 2 * 0 + 1 by simp at hK ⊢; omega,
        raise_odd, List.cons_append, List.cons_append,
        ← u_mul_right_snoc, show L ++ [b, b] = L ++ [b] ++ [b] by simp, right_ends]
    obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨a, L, b, rfl⟩ := MagicUnitary.exists_ends (K := K) (by omega)
    simp only [List.length_cons, List.length_append, List.length_nil] at hK
    rw [lower_right_ends a b (by omega) (by omega), ih (p - 2) (by omega) i (by omega) (by omega) L (by omega),
      show 2 * p - (i + 2) = 2 * (p - 2) - i + 2 by omega,
      raise_right_ends a b (by omega)]

theorem map_lower (ι : A →ₗ[ℂ] H) (i : ℕ) (F : Word N → A) (I : Word N) :
    lower i (fun K => ι (F K)) I = ι (lower i F I) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> simp [map_cap, map_merge]

theorem map_raise (ι : A →ₗ[ℂ] H) (i : ℕ) (F : Word N → A) (I : Word N) :
    raise i (fun K => ι (F K)) I = ι (raise i F I) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd' <;> simp [map_single, map_dup]

theorem isTower_right (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) :
    IsTower x fun K => ι (M.right K) where
  unit := by
    have := hι.inner_eq 1 1 isPolynomial_one isPolynomial_one
    rw [star_one, one_mul, φ.one] at this
    have h : ‖ι 1‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), this]
      simp
    rw [right_nil]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  single := by
    have : (mass 1 (fun K => ι (M.right K)) : ℂ) = x := by
      rw [← dot_self, dot, sum_words_succ, ← state_character hι, character, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_words_zero, right_singleton, hι.inner_eq _ _ (isPolynomial_u a a) (isPolynomial_u a a),
        M.star_u, M.idem]
    exact_mod_cast this
  below p i hi I hI := by rw [map_lower, map_raise, lower_right_below i hi I hI]
  above p i hi hip I hI := by rw [map_lower, map_raise, lower_right_above i hi hip I hI]
  middle p I hI := by
    rcases p.eq_zero_or_pos with rfl | hp
    · rw [List.length_eq_zero_iff.1 hI, show 0 = 2 * 0 by rfl, lower_even, cap_zero]
      simp only [right_singleton, right_nil]
      rw [← map_sum, ← character, hι.map_character]
      simp [eigenvalue]
    · exact (isList_right hN hι).middle p hp I hI
  ends i k K L h := by
    have hterm : ∀ j, ⟪ι (M.right (i :: (K ++ [j]))), ι (M.right (k :: (L ++ [j])))⟫_ℂ =
        φ.φ (star (M.right K) * (if i = k then M.u j i else 0) * M.right L) := fun j => by
      rw [hι.inner_eq _ _ (isPolynomial_right _) (isPolynomial_right _), right_ends, right_ends,
        star_mul, M.star_u, ← row_mul]
      simp only [mul_assoc]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    split_ifs with hik
    · rw [M.col, mul_one, hι.inner_eq _ _ (isPolynomial_right _) (isPolynomial_right _)]
    · simp

def MagicUnitary.SpectralState.HasListBound (φ : M.SpectralState x) (U : ℕ → ℝ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : A →ₗ[ℂ] H),
    φ.IsRepresentation ι → IsList x U fun K => ι (M.right K)

theorem MagicUnitary.SpectralState.hasListBound_upper (hN : 4 ≤ N) (φ : M.SpectralState x) :
    φ.HasListBound (upperBound (N : ℝ) x) := fun _ _ _ _ hι => isList_right hN hι

end Lists

namespace IsTower

theorem height_zero (hb : IsTower x b) : height 0 b = 1 := by
  simp [height, mass, strip, sum_words_zero, hb.unit]

theorem height_one (hN : 4 ≤ N) (hb : IsTower x b) : height 1 b = x * (1 - x / N) := by
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  have h := mass_peel (m := 0) (n := 0) hN (isKilled_strip hN (s := 1) (n := 0) b (by omega)) (by omega)
  have hlower := hb.mass_lower_top hN 0
  have hmass : mass 1 (strip 0 b) = x := hb.single
  simp only [mul_zero] at hlower
  rw [hlower, hmass, hb.height_zero] at h
  rw [height, show 2 * 1 - 1 = 0 + 1 by rfl, strip, h]
  simp [stepFactor, ladder, eigenvalue, dimension, endedDimension]
  field_simp

theorem height_eq (hN : 5 ≤ N) (hx : x ≠ 0) (hb : IsTower x b) (s : ℕ) :
    height s b = exactBound N x s := by
  have hN' : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  have hd := fun i => (dimension_pos (y := N) (by linarith) i).ne'
  have he := fun i => (endedDimension_pos (y := N) (by linarith) i).ne'
  induction s using Nat.twoStepInduction with
  | zero => exact hb.height_zero
  | one =>
    rw [hb.height_one (by omega), exactBound, exactBound, show 0 + 1 = 2 * 0 + 1 by rfl,
      heightRatio_odd]
    simp [dimension, endedDimension]
    field_simp
  | more q h₀ h₁ =>
    rw [hb.height_succ_succ (by omega), h₀, h₁, exactBound, exactBound]
    obtain ⟨i, rfl | rfl⟩ := q.even_or_odd'
    · have hsquare := dimension_square_add (N : ℝ) i
      obtain ⟨hD', hE'⟩ := dimension_double_succ (N : ℝ) i
      have hE := (dimension_double (N : ℝ) i).2
      have hp := he (2 * i)
      have hp' := he (2 * i + 1)
      rw [hE] at hp
      rw [hE'] at hp'
      have step := heightRatio_step_even (x := x) (d := dimension (N : ℝ) i)
        (e := endedDimension (N : ℝ) i) hN₀ hx (hd i) (right_ne_zero_of_mul hp)
        (right_ne_zero_of_mul hp') (hd (2 * i)) (hd (2 * i + 1)) (by linear_combination 2 * hsquare)
        (by rw [hD']; linear_combination
              (dimension (N : ℝ) i ^ 2 + N * endedDimension (N : ℝ) i ^ 2 -
                N * dimension (N : ℝ) i * endedDimension (N : ℝ) i + 1) * hsquare)
        (heightRatio_odd (N : ℝ) x i |>.trans (by rw [hE]))
      rw [← hE, ← hE', ← heightRatio_even (N : ℝ) x i] at step
      rw [secondFactor, stepFactor, stepFactor, stepFactor,
        show 2 * (2 * i) + 1 + 1 = 2 * (2 * i + 1) by ring,
        show exactBound N x (2 * i + 1) = exactBound N x (2 * i) * heightRatio N x (2 * i + 1) from rfl]
      simp only [ladder_even, ladder_odd, show ladder N 0 = 1 from ladder_even N 0,
        show eigenvalue x (2 * i + 1) = 1 by simp [eigenvalue]]
      linear_combination (norm := skip) exactBound N x (2 * i) * step
      field_simp
      ring
    · have hsquare := dimension_square_add (N : ℝ) i
      have hd' := dimension_eq_mul_sub (N : ℝ) i
      have he' := dimension_eq_add (N : ℝ) i
      rw [hd'] at he'
      obtain ⟨hD', hE'⟩ := dimension_double (N : ℝ) (i + 1)
      have hE := (dimension_double_succ (N : ℝ) i).2
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at hD' hE'
      have hp := he (2 * i + 1)
      have hp' := he (2 * i + 1 + 1)
      rw [hE] at hp
      rw [hE'] at hp'
      have step := heightRatio_step_odd (x := x) (d := dimension (N : ℝ) (i + 1))
        (e := endedDimension (N : ℝ) i) hN₀ hx (he i) (right_ne_zero_of_mul hp)
        (right_ne_zero_of_mul hp') (hd (2 * i + 1)) (hd (2 * i + 1 + 1))
        (by
          rw [show endedDimension (N : ℝ) (i + 1) = dimension (N : ℝ) (i + 1) -
            endedDimension (N : ℝ) i by linarith, hd']
          linear_combination 2 * hsquare)
        (by
          rw [hD', show endedDimension (N : ℝ) (i + 1) = dimension (N : ℝ) (i + 1) -
            endedDimension (N : ℝ) i by linarith, hd']
          linear_combination
              (dimension (N : ℝ) i ^ 2 + N * endedDimension (N : ℝ) i ^ 2 -
                N * dimension (N : ℝ) i * endedDimension (N : ℝ) i + 1) * hsquare)
        (heightRatio_even (N : ℝ) x i |>.trans (by rw [hE]))
      rw [← hE, ← hE', show 2 * i + 1 + 1 = 2 * (i + 1) by ring,
        ← heightRatio_odd (N : ℝ) x (i + 1)] at step
      rw [secondFactor, stepFactor, stepFactor, stepFactor,
        show 2 * (2 * i + 1) + 1 + 1 = 2 * (2 * (i + 1)) by ring,
        show exactBound N x (2 * i + 1 + 1) =
          exactBound N x (2 * i + 1) * heightRatio N x (2 * i + 1 + 1) from rfl,
        show 2 * i + 1 + 1 = 2 * (i + 1) by ring]
      simp only [ladder_even, ladder_odd, show ladder N 0 = 1 from ladder_even N 0,
        show eigenvalue x (2 * (i + 1)) = x by simp [eigenvalue]]
      linear_combination (norm := skip) exactBound N x (2 * i + 1) * step
      field_simp
      ring

theorem exactBound_nonneg (hN : 5 ≤ N) (hx : x ≠ 0) (hb : IsTower x b) (s : ℕ) :
    0 ≤ exactBound N x s := by
  rw [← hb.height_eq hN hx]
  exact mass_nonneg _ _

theorem isList (hN : 5 ≤ N) (hx : x ≠ 0) (hb : IsTower x b) : IsList x (exactBound N x) b where
  side p hp i hi hip y hy := by
    obtain ⟨j, hj, hlower⟩ : ∃ j < 2 * p - 1, ∀ I, I.length = p → lower i b I = raise j b I := by
      rcases Nat.lt_or_ge i p with h | h
      · exact ⟨2 * p - 2 - i, by omega, hb.below p i h⟩
      · exact ⟨2 * p - i, by omega, hb.above p i hi (by omega)⟩
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [dot_congr (fun _ _ => rfl) hlower, ← star_dot, dot_raise (by omega),
      dot_eq_zero_right fun K hK => hy j hj K (by omega), star_zero]
  middle p _ I hI := hb.middle p I hI
  nonneg s _ := hb.exactBound_nonneg hN hx s
  bound s _ c hc := by
    rw [← hb.height_eq hN hx]
    exact norm_dot_le_height hc b

end IsTower

theorem MagicUnitary.SpectralState.hasListBound_exact {A : Type*} [CStarAlgebra A]
    {M : MagicUnitary N A} (hN : 5 ≤ N) (hx : x ≠ 0) (φ : M.SpectralState x) :
    φ.HasListBound (exactBound N x) :=
  fun _ _ _ _ hι => (isTower_right (by omega) hι).isList hN hx

end MaxQSub.General
