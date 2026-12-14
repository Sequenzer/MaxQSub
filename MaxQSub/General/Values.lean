import MaxQSub.General.Lists

namespace MaxQSub.General

open scoped InnerProductSpace
open Matrix Function

namespace MagicUnitary

variable {N : ℕ} {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {x : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {φ : M.SpectralState x}
  {ι : A →ₗ[ℂ] H} {r s t : ℕ} {w : Word N → ℂ}

section Cuts

variable (M ι) in
noncomputable def value (s t : ℕ) (z : Word N → ℂ) : ℂ :=
  dot t (slice s z fun K => ι (M.right K.reverse)) fun K => ι (M.right K)

theorem value_eq (s t : ℕ) (z : Word N → ℂ) : M.value ι s t z =
    ∑ K ∈ words N t, ∑ L ∈ words N s,
      z (L ++ K) * ⟪ι (M.right L.reverse), ι (M.right K)⟫_ℂ := by
  simp [value, dot, slice, sum_inner, inner_smul_left]

theorem value_rotate (hι : φ.IsRepresentation ι) (s t : ℕ) (z : Word N → ℂ) :
    M.value ι (s + 2) t (rotate z) = M.value ι s (t + 2) z := by
  have key : ∀ (i j : Fin N) (K L : Word N), ⟪ι (M.right (j :: L ++ [i]).reverse), ι (M.right K)⟫_ℂ =
      ⟪ι (M.right L.reverse), ι (M.right (i :: (K ++ [j])))⟫_ℂ := fun i j K L => by
    rw [show (j :: L ++ [i]).reverse = i :: (L.reverse ++ [j]) by simp, right_ends, right_ends,
      hι.inner_eq _ _ ((isPolynomial_u _ _).mul (isPolynomial_right _)) (isPolynomial_right _),
      hι.inner_eq _ _ (isPolynomial_right _) ((isPolynomial_u _ _).mul (isPolynomial_right _)),
      star_mul, star_u, mul_assoc]
  rw [value_eq, value_eq]
  calc _ = ∑ K ∈ words N t, ∑ j, ∑ L ∈ words N s, ∑ i,
        z (L ++ i :: (K ++ [j])) * ⟪ι (M.right L.reverse), ι (M.right (i :: (K ++ [j])))⟫_ℂ := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [show s + 2 = s + 1 + 1 from rfl, sum_words_succ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sum_words_snoc]
        refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun i _ => ?_
        rw [← List.cons_append, key]
        simp [rotate]
    _ = ∑ i, ∑ K ∈ words N t, ∑ j, ∑ L ∈ words N s,
        z (L ++ i :: (K ++ [j])) * ⟪ι (M.right L.reverse), ι (M.right (i :: (K ++ [j])))⟫_ℂ := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
        rw [show t + 2 = t + 1 + 1 from rfl, sum_words_succ]
        exact Finset.sum_congr rfl fun i _ => (sum_words_snoc t fun K => ∑ L ∈ words N s,
          z (L ++ i :: K) * ⟪ι (M.right L.reverse), ι (M.right (i :: K))⟫_ℂ).symm

theorem isRecut (hι : φ.IsRepresentation ι) :
    IsRecut (fun K => ι (M.right K.reverse)) fun K => ι (M.right K) :=
  fun s t u => value_rotate hι s t u

theorem value_iterate (hι : φ.IsRepresentation ι) (s t j : ℕ) (z : Word N → ℂ) :
    M.value ι (s + 2 * j) t (MagicUnitary.rotate^[j] z) = M.value ι s (t + 2 * j) z := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', show s + 2 * (j + 1) = s + 2 * j + 2 by ring,
      value_rotate hι, ih, show t + 2 + 2 * j = t + 2 * (j + 1) by ring]

theorem star_value (s t : ℕ) (z : Word N → ℂ) :
    star (M.value ι s t z) = M.value ι t s (conjReverse z) := by
  rw [value_eq, value_eq, star_sum, ← sum_words_reverse, Finset.sum_congr rfl fun K _ =>
    star_sum _ _, Finset.sum_comm, ← sum_words_reverse]
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun K _ => ?_
  rw [star_mul', Complex.star_def, inner_conj_symm]
  simp [conjReverse]

end Cuts

section Transfer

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

theorem coeff_self_mul {P Q : Word N} (hP : P.length < 2) (h : P.length = Q.length) :
    M.coeff P P * M.coeff P Q = (if P = Q then M.coeff P P else 0) ∧
      M.coeff P Q * M.coeff P P = if P = Q then M.coeff P P else 0 := by
  rcases P with _ | ⟨a, _ | ⟨b, P⟩⟩
  · simp [List.length_eq_zero_iff.1 h.symm, coeff]
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 h.symm
    by_cases hab : a = b
    · simp [hab, coeff, M.idem]
    · simp [hab, coeff, M.row_orth a hab, M.row_orth a (Ne.symm hab)]
  · simp at hP

variable {α β : ℕ}

theorem sum_strip (hα : α < 2) (hβ : β < 2) (hw : M.IsFixed (α + r + (β + s)) w) {P Q K J : Word N}
    (hP : P.length = α) (hQ : Q.length = β) (hK : K.length = r) (hJ : J.length = s) :
    ∑ I ∈ words N r, w (P ++ I ++ (Q ++ J)) • (M.coeff P P * M.coeff K I * M.coeff Q Q) =
      ∑ L ∈ words N s, w (P ++ K ++ (Q ++ L)) •
        (M.coeff P P * star (M.coeff L J) * M.coeff Q Q) := by
  have hleft := fun P' (h : P'.length = α) => (coeff_self_mul (M := M) (P := P) (Q := P')
    (by omega) (by omega)).1
  have hright := fun Q' (h : Q'.length = β) => (coeff_self_mul (M := M) (P := Q) (Q := Q')
    (by omega) (by omega)).2
  symm
  calc _ = ∑ L ∈ words N s, ∑ P' ∈ words N α, ∑ I ∈ words N r, ∑ Q' ∈ words N β, ∑ J' ∈ words N s,
        w (P' ++ I ++ (Q' ++ J')) • (M.coeff P P * M.coeff P P' * M.coeff K I * M.coeff Q Q' *
          (M.coeff L J' * star (M.coeff L J)) * M.coeff Q Q) := by
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [mem_words] at hL
        have := congrArg (fun y => M.coeff P P * y * star (M.coeff L J) * M.coeff Q Q)
          (hw (P ++ K ++ (Q ++ L)) (by simp; omega))
        simp only [mul_smul_comm, smul_mul_assoc, mul_one] at this
        rw [← this, sum_words_add, sum_words_add]
        simp only [sum_words_add β s, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun P' hP' => Finset.sum_congr rfl fun I hI =>
          Finset.sum_congr rfl fun Q' hQ' => Finset.sum_congr rfl fun J' hJ' => ?_
        rw [mem_words] at hP' hI hQ' hJ'
        rw [coeff_append _ (by simp; omega), coeff_append _ (by omega), coeff_append _ (by omega)]
        simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = ∑ P' ∈ words N α, ∑ I ∈ words N r, ∑ Q' ∈ words N β, ∑ J' ∈ words N s, ∑ L ∈ words N s,
        w (P' ++ I ++ (Q' ++ J')) • (M.coeff P P * M.coeff P P' * M.coeff K I * M.coeff Q Q' *
          (M.coeff L J' * star (M.coeff L J)) * M.coeff Q Q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun P' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Q' _ => Finset.sum_comm
    _ = ∑ P' ∈ words N α, ∑ I ∈ words N r, ∑ Q' ∈ words N β,
        w (P' ++ I ++ (Q' ++ J)) • (M.coeff P P * M.coeff P P' * M.coeff K I *
          (M.coeff Q Q' * M.coeff Q Q)) := by
        refine Finset.sum_congr rfl fun P' _ => Finset.sum_congr rfl fun I _ =>
          Finset.sum_congr rfl fun Q' _ => ?_
        simp only [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [Finset.sum_eq_single_of_mem J (mem_words.2 hJ) fun J' hJ' hne => by
          rw [sum_coeff_mul_star_coeff (mem_words.1 hJ') hJ, ite_eq_right hne]; simp,
          sum_coeff_mul_star_coeff hJ hJ, ite_eq_left rfl, mul_one, mul_assoc]
    _ = _ := by
        rw [Finset.sum_eq_single_of_mem P (mem_words.2 hP) fun P' hP' hne =>
          Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun Q' _ => by
            rw [hleft P' (mem_words.1 hP'), ite_eq_right hne.symm]; simp]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_eq_single_of_mem Q (mem_words.2 hQ) fun Q' hQ' hne => by
          rw [hright Q' (mem_words.1 hQ'), ite_eq_right hne.symm]; simp,
          hright Q hQ, ite_eq_left rfl, hleft P hP, ite_eq_left rfl]

noncomputable def gramValue (φ : M.SpectralState x) (α β r s : ℕ) (w : Word N → ℂ) : ℂ :=
  ∑ P ∈ words N α, ∑ Q ∈ words N β, ∑ I ∈ words N r, ∑ K ∈ words N r, ∑ J ∈ words N s,
    w (P ++ I ++ (Q ++ J)) * star (w (P ++ K ++ (Q ++ J))) *
      φ.φ (M.coeff P P * M.coeff K I * M.coeff Q Q)

theorem gramValue_transfer (hα : α < 2) (hβ : β < 2) (hw : M.IsFixed (α + r + (β + s)) w)
    {w' : Word N → ℂ} (hw' : ∀ P Q I J : Word N, P.length = α → Q.length = β →
      w' (P ++ J ++ (Q ++ I)) = star (w (P ++ I.reverse ++ (Q ++ J.reverse)))) :
    gramValue φ α β r s w = gramValue φ α β s r w' := by
  refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun Q hQ => ?_
  rw [mem_words] at hP hQ
  calc _ = ∑ K ∈ words N r, ∑ J ∈ words N s, star (w (P ++ K ++ (Q ++ J))) *
        φ.φ (∑ I ∈ words N r, w (P ++ I ++ (Q ++ J)) •
          (M.coeff P P * M.coeff K I * M.coeff Q Q)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_smul, smul_eq_mul]
        ring
    _ = ∑ K ∈ words N r, ∑ J ∈ words N s, ∑ L ∈ words N s, star (w (P ++ K ++ (Q ++ J))) *
        (w (P ++ K ++ (Q ++ L)) * φ.φ (M.coeff P P * star (M.coeff L J) * M.coeff Q Q)) := by
        refine Finset.sum_congr rfl fun K hK => Finset.sum_congr rfl fun J hJ => ?_
        rw [sum_strip hα hβ hw hP hQ (mem_words.1 hK) (mem_words.1 hJ), map_sum, Finset.mul_sum]
        simp only [map_smul, smul_eq_mul]
    _ = _ := by
        rw [Finset.sum_comm, ← sum_words_reverse]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.sum_comm, ← sum_words_reverse]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [← sum_words_reverse]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [mem_words] at hJ hL
        rw [hw' P Q K J hP hQ, hw' P Q K L hP hQ, star_star,
          star_coeff _ (by simp; omega), List.reverse_reverse, List.reverse_reverse]
        ring

end Transfer

section Evaluation

variable (φ) in
noncomputable def traceValue (B : LetterMatrix N r) : ℂ :=
  ∑ I ∈ words N r, ∑ K ∈ words N r, vec B (I ++ K.reverse) * φ.φ (M.coeff K I)

theorem value_zero (hι : φ.IsRepresentation ι) (t : ℕ) (z : Word N → ℂ) :
    M.value ι 0 t z = ∑ K ∈ words N t, z K * φ.φ (M.right K) := by
  rw [value_eq]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [sum_words_zero, List.reverse_nil, right_nil, hι.inner_eq _ _ isPolynomial_one
    (isPolynomial_right K), star_one, one_mul, List.nil_append]

theorem value_one (hι : φ.IsRepresentation ι) (t : ℕ) (z : Word N → ℂ) :
    M.value ι 1 t z = ∑ a, ∑ K ∈ words N t, z (a :: K) * φ.φ (M.u a a * M.right K) := by
  rw [value_eq, Finset.sum_comm, sum_words_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_words_zero]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [List.reverse_singleton, right_singleton, hι.inner_eq _ _ (isPolynomial_u a a)
    (isPolynomial_right K), star_u, List.singleton_append]

theorem value_even (hι : φ.IsRepresentation ι) (r : ℕ) (z : Word N → ℂ) :
    M.value ι 0 (2 * r) z =
      ∑ I ∈ words N r, ∑ K ∈ words N r, z (I ++ K.reverse) * φ.φ (M.coeff K I) := by
  rw [value_zero hι, two_mul, sum_words_add]
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [← sum_words_reverse]
  exact Finset.sum_congr rfl fun K hK => by
    rw [right_append ((mem_words.1 hI).trans (mem_words.1 hK).symm)]

theorem value_odd (hι : φ.IsRepresentation ι) (r : ℕ) (z : Word N → ℂ) :
    M.value ι 0 (2 * r + 1) z = ∑ b, ∑ I ∈ words N r, ∑ K ∈ words N r,
      z (I ++ b :: K.reverse) * φ.φ (M.coeff K I * M.u b b) := by
  rw [value_zero hι, show 2 * r + 1 = r + (r + 1) by ring, sum_words_add]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_words_reverse]
  exact Finset.sum_congr rfl fun K hK => by
    rw [right_middle ((mem_words.1 hI).trans (mem_words.1 hK).symm)]

theorem value_inner (hι : φ.IsRepresentation ι) (r : ℕ) (z : Word N → ℂ) :
    M.value ι 1 (2 * r + 1) z = ∑ a, ∑ b, ∑ I ∈ words N r, ∑ K ∈ words N r,
      z (a :: (I ++ b :: K.reverse)) * φ.φ (M.u a a * M.coeff K I * M.u b b) := by
  rw [value_one hι]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show 2 * r + 1 = r + (r + 1) by ring, sum_words_add]
  symm
  rw [Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_words_reverse]
  exact Finset.sum_congr rfl fun K hK => by
    rw [right_middle ((mem_words.1 hI).trans (mem_words.1 hK).symm), mul_assoc]

theorem value_gramVector (hι : φ.IsRepresentation ι) (w : Word N → ℂ) :
    M.value ι 0 (2 * r) (gramVector r s w) = gramValue φ 0 0 r s w := by
  rw [value_even hι, gramValue]
  simp only [sum_words_zero, coeff, one_mul, mul_one, List.nil_append]
  refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun K _ => ?_
  rw [gramVector_append w (mem_words.1 hI), intervalGram, Finset.sum_mul]

theorem value_lower_gramVector (hι : φ.IsRepresentation ι) (w : Word N → ℂ) :
    M.value ι 0 (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w)) =
      gramValue φ 0 1 r s w := by
  rw [value_odd hι, gramValue]
  simp only [sum_words_zero, sum_words_succ, coeff, one_mul, mul_one, List.nil_append,
    List.cons_append]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun I hI =>
    Finset.sum_congr rfl fun K _ => ?_
  rw [lower_gramVector w (mem_words.1 hI), List.reverse_reverse, Finset.sum_mul]

theorem value_closeEnds_gramVector (hι : φ.IsRepresentation ι) (w : Word N → ℂ) :
    M.value ι 1 (2 * r + 1) (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w))) =
      gramValue φ 1 1 r s w := by
  rw [value_inner hι, gramValue]
  simp only [sum_words_zero, sum_words_succ, coeff, mul_one, List.nil_append, List.cons_append]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun K _ => ?_
  rw [closeEnds_gramVector w (mem_words.1 hI), List.reverse_reverse, Finset.sum_mul]

theorem value_vec (hι : φ.IsRepresentation ι) (B : LetterMatrix N r) :
    M.value ι 0 (2 * r) (vec B) = traceValue φ B := value_even hι r _

theorem vec_eq_zero_of_last {B : LetterMatrix N (r + 1)} (hB : ∀ a, Commute B (letterIs (Fin.last r) a))
    {a b : Fin N} (hab : a ≠ b) {I K : Word N} (hI : I.length = r) (hK : K.length = r) :
    vec B (I ++ a :: b :: K) = 0 := by
  obtain ⟨g, hg⟩ := exists_ofFn hI
  obtain ⟨h, hh⟩ := exists_ofFn (I := K.reverse) (r := r) (by simpa using hK)
  have hword : I ++ a :: b :: K = List.ofFn (Fin.snoc (α := fun _ => Fin N) g a) ++
      (List.ofFn (Fin.snoc (α := fun _ => Fin N) h b)).reverse := by
    rw [ofFn_snoc, ofFn_snoc]
    simp [hg, hh]
  rw [hword, vec_ofFn]
  have := congrFun (congrFun (hB a).eq (Fin.snoc g a)) (Fin.snoc h b)
  simpa [letterIs, hab.symm] using this.symm

theorem traceValue_eq_odd {B : LetterMatrix N (r + 1)}
    (hB : ∀ a, Commute B (letterIs (Fin.last r) a)) : traceValue φ B =
      ∑ b, ∑ I ∈ words N r, ∑ K ∈ words N r,
        vec B (I ++ b :: b :: K.reverse) * φ.φ (M.coeff K I * M.u b b) := by
  rw [traceValue, sum_words_snoc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun I hI => ?_
  rw [sum_words_snoc]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [mem_words] at hI hK
  rw [Finset.sum_eq_single b (fun c _ hc => by
    have := vec_eq_zero_of_last hB hc.symm hI (K := K.reverse) (by simpa using hK)
    rw [show I ++ [b] ++ (K ++ [c]).reverse = I ++ b :: c :: K.reverse by simp, this, zero_mul])
    (by simp), coeff_append _ (by omega)]
  simp [coeff]

theorem value_lower_vec (hι : φ.IsRepresentation ι) {B : LetterMatrix N (r + 1)}
    (hB : ∀ a, Commute B (letterIs (Fin.last r) a)) :
    M.value ι 0 (2 * r + 1) (lower (2 * r + 1) (vec B)) = traceValue φ B := by
  rw [value_odd hι, traceValue_eq_odd hB]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun I hI =>
    Finset.sum_congr rfl fun K _ => ?_
  rw [lower_odd, merge_at _ (mem_words.1 hI)]

theorem value_closeEnds_vec (hι : φ.IsRepresentation ι) {B : LetterMatrix N (r + 2)}
    (hfirst : ∀ a, Commute B (letterIs 0 a))
    (hlast : ∀ a, Commute B (letterIs (Fin.last (r + 1)) a)) :
    M.value ι 1 (2 * r + 1) (closeEnds (lower (2 * r + 3) (vec B))) = traceValue φ B := by
  rw [value_inner hι, traceValue_eq_odd hlast, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_words_succ]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun I hI => ?_
  rw [mem_words] at hI
  rw [sum_words_succ, Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun K hK => by
    have := vec_eq_zero_of_ends hfirst hc.symm (K := I ++ b :: b :: K.reverse)
      (by simp [mem_words.1 hK]; omega)
    rw [show a :: I ++ b :: b :: (c :: K).reverse = a :: (I ++ b :: b :: K.reverse ++ [c]) by simp,
      this, zero_mul]) (by simp)]
  refine Finset.sum_congr rfl fun K _ => ?_
  have := merge_at (r := r + 1) (vec B) (P := a :: I) (by simp [hI]) b (K.reverse ++ [a])
  rw [closeEnds_cons, show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd,
    show a :: (I ++ b :: K.reverse ++ [a]) = a :: I ++ b :: (K.reverse ++ [a]) by simp, this, coeff]
  simp

end Evaluation

section Recursion

theorem traceValue_eq (B : LetterMatrix N r) : traceValue φ B =
    ∑ g, ∑ h, B g h * φ.φ (M.coeff (List.ofFn h) (List.ofFn g)) := by
  simp [traceValue, sum_words_eq_sum_ofFn, vec_ofFn]

theorem traceValue_sub (B C : LetterMatrix N r) :
    traceValue φ (B - C) = traceValue φ B - traceValue φ C := by
  simp [traceValue_eq, sub_mul, Finset.sum_sub_distrib]

theorem traceValue_smul (c : ℝ) (B : LetterMatrix N r) :
    traceValue φ (c • B) = c * traceValue φ B := by
  simp [traceValue_eq, Finset.mul_sum, mul_assoc]

theorem sum_smul_coeff_comm {X : LetterMatrix N r} (hX : M.IsFixed (2 * r) (vec X))
    (g k : Fin r → Fin N) :
    ∑ h, X h g • M.coeff (List.ofFn k) (List.ofFn h) =
      ∑ h, X k h • M.coeff (List.ofFn h) (List.ofFn g) := by
  have := sum_strip (α := 0) (β := 0) (r := r) (s := r) (w := vec X) (by omega) (by omega)
    (by convert hX using 1; ring) (P := []) (Q := []) (K := List.ofFn k)
    (J := (List.ofFn g).reverse) rfl rfl (by simp) (by simp)
  simp only [coeff, one_mul, mul_one, List.nil_append] at this
  conv_rhs at this => rw [← sum_words_reverse]
  simp only [sum_words_eq_sum_ofFn, vec_ofFn] at this
  rw [this]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [star_coeff _ (by simp), List.reverse_reverse, List.reverse_reverse]

theorem traceValue_mul_comm (B : LetterMatrix N r) {X : LetterMatrix N r}
    (hX : M.IsFixed (2 * r) (vec X)) : traceValue φ (B * X) = traceValue φ (X * B) := by
  have key : ∀ g k, ∑ h, X k h * φ.φ (M.coeff (List.ofFn h) (List.ofFn g)) =
      ∑ h, X h g * φ.φ (M.coeff (List.ofFn k) (List.ofFn h)) := fun g k => by
    simpa [map_sum] using (congrArg φ.φ (sum_smul_coeff_comm hX g k)).symm
  simp only [traceValue_eq, Matrix.mul_apply, Finset.sum_mul]
  calc _ = ∑ g, ∑ k, B g k * ∑ h, X k h * φ.φ (M.coeff (List.ofFn h) (List.ofFn g)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_comm]
        simp [Finset.mul_sum, mul_assoc]
    _ = ∑ g, ∑ k, ∑ h, B g k * (X h g * φ.φ (M.coeff (List.ofFn k) (List.ofFn h))) := by
        simp [key, Finset.mul_sum]
    _ = ∑ h, ∑ k, ∑ g, B g k * (X h g * φ.φ (M.coeff (List.ofFn k) (List.ofFn h))) := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun g _ => by ring

noncomputable def ladderProjection (N : ℕ) (c : ℕ → ℝ) (o r n : ℕ) : LetterMatrix N r :=
  jonesWenzl c (fun i => generator N r (i + o)) n

variable {c : ℕ → ℝ} {o n : ℕ}

theorem isFixed_ladder (hn : n + o ≤ 2 * r - 1) :
    M.IsFixed (2 * r) (vec (ladderProjection N c o r n)) := by
  have := isNoncrossing_vec_jonesWenzl_mul (c := c) hn (isNoncrossing_vec_one (N := N) (r := r))
  rw [mul_one] at this
  exact this.isFixed M

theorem isFixed_generator {i : ℕ} (hi : i < 2 * r - 1) : M.IsFixed (2 * r) (vec (generator N r i)) := by
  have := isNoncrossing_vec_generator_mul hi (isNoncrossing_vec_one (N := N) (r := r))
  rw [mul_one] at this
  exact this.isFixed M

theorem traceValue_ladder_succ (hN : N ≠ 0)
    (hc : IsCoefficient (fun i => weight N (i + o)) c) (hn : n + o < 2 * r - 1) :
    traceValue φ (ladderProjection N c o r (n + 1)) = traceValue φ (ladderProjection N c o r n) -
      (weight N (n + o) : ℂ)⁻¹ *
        traceValue φ (generator N r (n + o) * ladderProjection N c o r (n - 1)) := by
  have hTL : IsTemperleyLieb (n + 1) (fun i => weight N (i + o)) fun i => generator N r (i + o) := by
    have h := isTemperleyLieb_generator (N := N) (r := r)
    exact ⟨fun i hi => h.sq _ (by omega),
      fun i hi => by simpa only [Nat.add_right_comm] using h.up (i + o) (by omega),
      fun i hi => by simpa only [Nat.add_right_comm] using h.down (i + o) (by omega),
      fun i j hij hj => h.comm _ _ (by omega) (by omega)⟩
  set e := generator N r (n + o) with he
  set f := ladderProjection N c o r n with hf
  set g := ladderProjection N c o r (n - 1) with hg
  set v := weight N (n + o) with hv
  have hv₀ : v ≠ 0 := by
    rw [hv, weight]
    split_ifs
    · exact_mod_cast hN
    · exact one_ne_zero
  have hff : f * f = f := jonesWenzl_mul_self hTL hc (by omega)
  have hee : e * e = v • e := hTL.sq n (by omega)
  have hfef : traceValue φ (f * e * f) = traceValue φ (e * f) := by
    rw [traceValue_mul_comm _ (isFixed_ladder (by omega)), ← mul_assoc, hff,
      ← traceValue_mul_comm _ (isFixed_ladder (by omega))]
  have hefe : (c n * v) * traceValue φ (e * f) = traceValue φ (e * g) := by
    have hcycle : (v : ℂ) * traceValue φ (e * f) = traceValue φ (e * f * e) := by
      rw [traceValue_mul_comm _ (isFixed_generator (by omega)), ← mul_assoc, hee, smul_mul_assoc,
        traceValue_smul]
    have hreduce : c n • (e * f * e) = e * g := by
      obtain _ | n := n
      · have hf₁ : f = 1 := rfl
        have hg₁ : g = 1 := rfl
        rw [hf₁, hg₁, mul_one, hee, smul_smul, hc.zero, one_smul]
      · have hgg : g * g = g := jonesWenzl_mul_self hTL hc (by omega)
        have hcomm : e * g = g * e :=
          (commute_jonesWenzl fun i hi => (hTL.comm i (n + 1) (by omega) (by omega)).symm).eq
        have hfg : f = g - c n • (g * generator N r (n + o) * g) := rfl
        have hdown : e * generator N r (n + o) * e = e := hTL.down n (by omega)
        have h₁ : e * g * e = v • (e * g) := by rw [hcomm, mul_assoc, hee, mul_smul_comm]
        have h₂ : e * (g * generator N r (n + o) * g) * e = e * g := by
          calc _ = (e * g) * generator N r (n + o) * (g * e) := by simp only [mul_assoc]
            _ = g * (e * generator N r (n + o) * e) * g := by
                rw [← hcomm, hcomm]; simp only [mul_assoc]; rw [hcomm]
            _ = _ := by rw [hdown, ← hcomm, mul_assoc, hgg]
        rw [hfg, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h₁, h₂, ← sub_smul, smul_smul,
          hc.succ n, one_smul]
    rw [mul_assoc, hcycle, ← traceValue_smul, hreduce]
  have hv₁ : (v : ℂ) ≠ 0 := by exact_mod_cast hv₀
  rw [show ladderProjection N c o r (n + 1) = f - c n • (f * e * f) from rfl, traceValue_sub,
    traceValue_smul, hfef, ← hefe]
  field_simp

theorem sum_snoc {E : Type*} [AddCommMonoid E] (F : (Fin (r + 1) → Fin N) → E) :
    ∑ g, F g = ∑ g : Fin r → Fin N, ∑ a, F (Fin.snoc (α := fun _ => Fin N) g a) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (Fin.snocEquiv fun _ => Fin N).sum_comp]
  rfl

theorem snoc_eq_iff {g h : Fin r → Fin N} {a b : Fin N} :
    Fin.snoc (α := fun _ => Fin N) g a = Fin.snoc (α := fun _ => Fin N) h b ↔ g = h ∧ a = b := by
  refine ⟨fun e => ⟨?_, ?_⟩, fun e => by rw [e.1, e.2]⟩
  · simpa using congrArg Fin.init e
  · simpa using congrFun e (Fin.last r)

noncomputable def embed : LetterMatrix N r →ₐ[ℝ] LetterMatrix N (r + 1) :=
  AlgHom.ofLinearMap
    { toFun := fun B => of fun g h =>
        if g (Fin.last r) = h (Fin.last r) then B (Fin.init g) (Fin.init h) else 0
      map_add' := fun B C => by
        ext g h
        simp only [of_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun a B => by
        ext g h
        simp only [of_apply, Matrix.smul_apply]
        split_ifs <;> simp }
    (by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.one_apply]
      rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self h]
      simp only [Fin.snoc_last, Fin.init_snoc, snoc_eq_iff]
      split_ifs <;> simp_all)
    (fun B C => by
      ext g h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.mul_apply, sum_snoc,
        Fin.snoc_last, Fin.init_snoc, ite_mul, zero_mul, mul_ite, mul_zero]
      split_ifs with h' <;> simp [h'])

theorem embed_snoc (B : LetterMatrix N r) (g h : Fin r → Fin N) (a b : Fin N) :
    embed B (Fin.snoc (α := fun _ => Fin N) g a) (Fin.snoc (α := fun _ => Fin N) h b) =
      if a = b then B g h else 0 := by
  simp [embed]

theorem embed_generator {i : ℕ} (hi : i < 2 * r - 1) :
    embed (generator N r i) = generator N (r + 1) i := by
  ext g h
  rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self h, embed_snoc]
  set g' := Fin.init g
  set h' := Fin.init h
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · have hx : (⟨x, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨x, by omega⟩ := rfl
    rw [generator_even (by omega), generator_even (by omega), hx, forget, forget]
    simp only [← Fin.snoc_update, snoc_eq_iff, exists_and_right]
    split_ifs <;> simp_all
  · have hx : (⟨x, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨x, by omega⟩ := rfl
    have hx' : (⟨x + 1, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨x + 1, by omega⟩ := rfl
    rw [generator_odd (by omega), generator_odd (by omega), hx, hx', same, same, diagonal_apply,
      diagonal_apply]
    simp only [snoc_eq_iff, Fin.snoc_castSucc]
    split_ifs <;> simp_all

theorem embed_ladder (hn : n + o ≤ 2 * r - 1) :
    embed (ladderProjection N c o r n) = ladderProjection N c o (r + 1) n := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    have := ih (by omega)
    simp only [ladderProjection, jonesWenzl] at this ⊢
    rw [map_sub, map_smul, map_mul, map_mul, this, embed_generator (by omega)]

theorem traceValue_succ (B : LetterMatrix N (r + 1)) : traceValue φ B =
    ∑ g, ∑ h, ∑ a, ∑ b, B (Fin.snoc (α := fun _ => Fin N) g a) (Fin.snoc (α := fun _ => Fin N) h b) *
      φ.φ (M.coeff (List.ofFn h) (List.ofFn g) * M.u b a) := by
  rw [traceValue_eq, sum_snoc]
  refine Finset.sum_congr rfl fun g _ => ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ofFn_snoc, ofFn_snoc, coeff_append _ (by simp)]
  simp [coeff]

theorem traceValue_embed (hι : φ.IsRepresentation ι) (B : LetterMatrix N r) :
    traceValue φ (embed B) = x * traceValue φ B := by
  rw [traceValue_succ, traceValue_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [embed_snoc, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, ← map_sum, sum_diagonal]
  rw [hι.state_mul_character (isPolynomial_coeff _ _)]
  ring

theorem traceValue_forget_embed (B : LetterMatrix N r) :
    traceValue φ (generator N (r + 1) (2 * r) * embed B) = N * traceValue φ B := by
  rw [traceValue_succ, traceValue_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hentry : ∀ a b, (generator N (r + 1) (2 * r) * embed B)
      (Fin.snoc (α := fun _ => Fin N) g a) (Fin.snoc (α := fun _ => Fin N) h b) = B g h :=
    fun a b => by
      rw [generator_even (by omega), forget_mul_apply]
      have : ∀ c, update (Fin.snoc (α := fun _ => Fin N) g a) ⟨r, by omega⟩ c =
          Fin.snoc (α := fun _ => Fin N) g c := fun c => Fin.update_snoc_last ..
      simp [this, embed_snoc]
  simp only [hentry, ← Finset.mul_sum, ← map_sum, M.col, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, smul_eq_mul]
  ring

theorem traceValue_same_embed {B : LetterMatrix N (r + 1)}
    (hB : ∀ a, Commute B (letterIs (Fin.last r) a)) :
    traceValue φ (generator N (r + 2) (2 * r + 1) * embed B) = traceValue φ B := by
  rw [traceValue_succ, traceValue_eq]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  have hentry : ∀ a b, (generator N (r + 2) (2 * r + 1) * embed B)
      (Fin.snoc (α := fun _ => Fin N) g a) (Fin.snoc (α := fun _ => Fin N) h b) =
        if g (Fin.last r) = a then if a = b then B g h else 0 else 0 := fun a b => by
    have hx : (⟨r, by omega⟩ : Fin (r + 2)) = Fin.castSucc (Fin.last r) := rfl
    have hx' : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := rfl
    rw [generator_odd (by omega), same, diagonal_mul, embed_snoc, hx, hx', Fin.snoc_castSucc,
      Fin.snoc_last]
    split_ifs <;> simp
  simp only [hentry, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_const_zero, Finset.mem_univ,
    ite_true]
  by_cases hgh : g (Fin.last r) = h (Fin.last r)
  · congr 2
    rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self h, ofFn_snoc, ofFn_snoc,
      coeff_append _ (by simp), Fin.snoc_last, hgh]
    simp [coeff, mul_assoc, M.idem]
  · have := congrFun (congrFun (hB (g (Fin.last r))).eq g) h
    simp only [letterIs, mul_diagonal, diagonal_mul, ite_true, one_mul, Ne.symm hgh, ite_false,
      mul_zero] at this
    rw [← this, zero_mul, zero_mul]

theorem traceValue_one : traceValue φ (1 : LetterMatrix N 0) = 1 := by
  simp [traceValue_eq, coeff, φ.one]

theorem traceValue_cap (hN : N ≠ 0) (hc : IsCoefficient (fun i => weight N (i + o)) c)
    (hn : n + o = 2 * r) (ho : o ≤ 2 * r - 1) :
    traceValue φ (ladderProjection N c o (r + 1) (n + 1)) =
      traceValue φ (ladderProjection N c o (r + 1) n) -
        traceValue φ (ladderProjection N c o r (n - 1)) := by
  have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [traceValue_ladder_succ hN hc (by omega), hn, ← embed_ladder (n := n - 1) (by omega),
    traceValue_forget_embed, weight, ite_eq_left (by omega), Complex.ofReal_natCast,
    inv_mul_cancel_left₀ hN₀]

theorem traceValue_merge (hN : N ≠ 0) (hc : IsCoefficient (fun i => weight N (i + o)) c)
    (hn : n + o = 2 * r + 1) :
    traceValue φ (ladderProjection N c o (r + 2) (n + 1)) =
      traceValue φ (ladderProjection N c o (r + 2) n) -
        traceValue φ (ladderProjection N c o (r + 1) (n - 1)) := by
  have hlast : ∀ a, Commute (ladderProjection N c o (r + 1) (n - 1)) (letterIs (Fin.last r) a) :=
    fun a => (commute_jonesWenzl fun i hi =>
      (commute_generator_letterIs (x := Fin.last r) (by omega) (by simp; omega) a).symm).symm
  rw [traceValue_ladder_succ hN hc (by omega), hn, ← embed_ladder (n := n - 1) (by omega),
    traceValue_same_embed hlast,
    weight, ite_eq_right (by omega), Complex.ofReal_one, inv_one, one_mul]

theorem traceValue_mul (hι : φ.IsRepresentation ι) (hn : n + o ≤ 2 * r - 1) :
    traceValue φ (ladderProjection N c o (r + 1) n) =
      x * traceValue φ (ladderProjection N c o r n) := by
  rw [← embed_ladder hn, traceValue_embed hι]

theorem traceValue_one_letter (hι : φ.IsRepresentation ι) :
    traceValue φ (1 : LetterMatrix N 1) = x := by
  have := traceValue_embed hι (1 : LetterMatrix N 0)
  rwa [map_one, traceValue_one, mul_one] at this

theorem traceValue_projections (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) (r : ℕ) :
    traceValue φ (partialProjection N r (2 * r - 1)) = (dimension x r : ℝ) ∧
      traceValue φ (partialProjection N (r + 1) (2 * r)) = ((x * endedDimension x r : ℝ) : ℂ) := by
  have hc : IsCoefficient (fun i => weight N (i + 0)) (coefficient N) := isCoefficient hN
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · refine (traceValue_one (φ := φ)).trans ?_
      simp [dimension]
    · refine (traceValue_one_letter hι).trans ?_
      simp [endedDimension]
  | succ r ih =>
    have h₁ : traceValue φ (partialProjection N (r + 1) (2 * (r + 1) - 1)) =
        (dimension x (r + 1) : ℝ) := by
      refine (traceValue_cap (n := 2 * r) (by omega) hc rfl (by omega)).trans ?_
      rw [show ladderProjection N (coefficient N) 0 (r + 1) (2 * r) =
        partialProjection N (r + 1) (2 * r) from rfl, show ladderProjection N (coefficient N) 0 r
        (2 * r - 1) = partialProjection N r (2 * r - 1) from rfl, ih.1, ih.2, dimension_eq_mul_sub]
      push_cast
      rfl
    refine ⟨h₁, (traceValue_merge (n := 2 * r + 1) (by omega) hc rfl).trans ?_⟩
    rw [traceValue_mul hι (by omega), show ladderProjection N (coefficient N) 0 (r + 1)
      (2 * r + 1) = partialProjection N (r + 1) (2 * (r + 1) - 1) from rfl, h₁,
      show ladderProjection N (coefficient N) 0 (r + 1) (2 * r + 1 - 1) =
        partialProjection N (r + 1) (2 * r) from rfl, ih.2, dimension_eq_add]
    push_cast
    ring

theorem traceValue_inner (hN : 4 ≤ N) (hι : φ.IsRepresentation ι) (r : ℕ) :
    traceValue φ (innerProjection N r) = ((x * dimension x (r + 1) : ℝ) : ℂ) := by
  have hc := isCoefficient_inner hN
  have key : ∀ r, traceValue φ (ladderProjection N (innerCoefficient N) 1 (r + 1) (2 * r - 1)) =
      ((x * dimension x r : ℝ) : ℂ) ∧
        traceValue φ (ladderProjection N (innerCoefficient N) 1 (r + 1) (2 * r)) =
          ((x * endedDimension x r : ℝ) : ℂ) := fun r => by
    induction r with
    | zero =>
      have := traceValue_one_letter hι
      exact ⟨this.trans (by simp [dimension]), this.trans (by simp [endedDimension])⟩
    | succ r ih =>
      have h₁ : traceValue φ (ladderProjection N (innerCoefficient N) 1 (r + 2) (2 * r + 1)) =
          ((x * dimension x (r + 1) : ℝ) : ℂ) := by
        refine (traceValue_merge (n := 2 * r) (by omega) hc rfl).trans ?_
        rw [traceValue_mul hι (by omega), ih.1, ih.2, dimension_eq_mul_sub]
        push_cast
        ring
      refine ⟨h₁, (traceValue_cap (n := 2 * r + 1) (by omega) hc rfl (by omega)).trans ?_⟩
      rw [h₁, Nat.add_sub_cancel, ih.2, dimension_eq_add]
      push_cast
      ring
  exact (key (r + 1)).1

end Recursion

end MagicUnitary

end MaxQSub.General
