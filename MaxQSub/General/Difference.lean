import MaxQSub.General.Estimate

namespace MaxQSub.General

open Matrix Function

variable {N r : ℕ}

theorem generator_mulVec {i : ℕ} (hi : i < 2 * r - 1) (v : Word N → ℂ) (g : Fin r → Fin N) :
    (generator N r i *ᵥ fun h => v (List.ofFn h)) g = raise i (lower i v) (List.ofFn g) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · have hsplit : List.ofFn g = (List.ofFn g).take x ++ g ⟨x, by omega⟩ ::
        (List.ofFn g).drop (x + 1) := by
      conv_lhs => rw [← List.take_append_drop x (List.ofFn g),
        List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hsingle := single_append (cap x v) ((List.ofFn g).take x) ((List.ofFn g).drop (x + 1))
      (g ⟨x, by omega⟩)
    have hcap := cap_append v ((List.ofFn g).take x) ((List.ofFn g).drop (x + 1))
    rw [List.length_take, List.length_ofFn, min_eq_left (by omega)] at hsingle hcap
    rw [raise_even, lower_even, hsplit, hsingle, hcap, generator_even (by omega), mulVec, dotProduct]
    simp only [forget_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [← ofFn_update g ⟨x, by omega⟩]
  · have hsplit : List.ofFn g = (List.ofFn g).take x ++ g ⟨x, by omega⟩ :: g ⟨x + 1, by omega⟩ ::
        (List.ofFn g).drop (x + 1 + 1) := by
      conv_lhs => rw [← List.take_append_drop x (List.ofFn g),
        List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
      simp
    have hdup := dup_append (merge x v) ((List.ofFn g).take x) ((List.ofFn g).drop (x + 1 + 1))
      (g ⟨x, by omega⟩) (g ⟨x + 1, by omega⟩)
    have hmerge := merge_append v ((List.ofFn g).take x) ((List.ofFn g).drop (x + 1 + 1))
      (g ⟨x, by omega⟩)
    rw [List.length_take, List.length_ofFn, min_eq_left (by omega)] at hdup hmerge
    rw [raise_odd, lower_odd, hsplit, hdup, hmerge, generator_odd (by omega), same, mulVec_diagonal]
    split_ifs with h
    · rw [one_mul]
      conv_lhs => rw [hsplit, ← h]
    · rw [zero_mul]

theorem vec_generator_mul {i : ℕ} (hi : i < 2 * r - 1) (A : LetterMatrix N r) {L : Word N}
    (hL : L.length = 2 * r) : vec (generator N r i * A) L = raise i (lower i (vec A)) L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  have hcol : ∀ g : Fin r → Fin N, A g h = vec A (List.ofFn g ++ (List.ofFn h).reverse) :=
    fun g => (vec_ofFn A g h).symm
  have := generator_mulVec hi (fun J => vec A (J ++ (List.ofFn h).reverse)) g
  rw [raise_prefix _ (by simp; omega), vec_ofFn, Matrix.mul_apply]
  simp only [hcol]
  refine this.trans (raise_congr (n := r - 1) i (fun J hJ => ?_) (by simp; omega))
  exact (lower_append_right _ (by omega) _).symm

theorem vec_sub (A B : LetterMatrix N r) {L : Word N} (hL : L.length = 2 * r) :
    vec (A - B) L = vec A L - vec B L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  simp [vec_ofFn]

theorem vec_smul (c : ℂ) (A : LetterMatrix N r) {L : Word N} (hL : L.length = 2 * r) :
    vec (c • A) L = c * vec A L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  simp [vec_ofFn]

theorem isNoncrossing_vec_generator_mul {i : ℕ} (hi : i < 2 * r - 1) {A : LetterMatrix N r}
    (hA : IsNoncrossing (2 * r) (vec A)) : IsNoncrossing (2 * r) (vec (generator N r i * A)) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * r = n + 1 := ⟨2 * r - 1, by omega⟩
  refine IsNoncrossing.congr ?_ fun L hL => vec_generator_mul hi A hL
  rw [hn] at hA ⊢
  exact (hA.lower (i := i) (by omega)).raise (by omega)

theorem isNoncrossing_vec_jonesWenzl_mul {c : ℕ → ℝ} {o n : ℕ} (hn : n + o ≤ 2 * r - 1)
    {A : LetterMatrix N r} (hA : IsNoncrossing (2 * r) (vec A)) :
    IsNoncrossing (2 * r) (vec (jonesWenzl c (fun i => generator N r (i + o)) n * A)) := by
  induction n generalizing A with
  | zero => simpa [jonesWenzl] using hA
  | succ n ih =>
    have hf := ih (by omega) hA
    have hfef := ih (by omega) (isNoncrossing_vec_generator_mul (i := n + o) (by omega) hf)
    refine (hf.add (hfef.smul (-(c n : ℂ)))).congr fun L hL => ?_
    rw [jonesWenzl, sub_mul, vec_sub _ _ hL, smul_mul_assoc, ← Complex.coe_smul, vec_smul _ _ hL,
      mul_assoc, mul_assoc]
    simp [sub_eq_add_neg]

def nested : ℕ → Word N → ℂ
  | 0 => fun _ => 1
  | r + 1 => dup r (single r (nested r))

theorem isNoncrossing_nested : ∀ r, IsNoncrossing (2 * r) (nested (N := N) r)
  | 0 => .unit
  | r + 1 =>
    have h : IsNoncrossing (2 * r + 1) (single r (nested r)) :=
      (isNoncrossing_nested r).single (by omega)
    h.dup (show r < 2 * r + 1 by omega)

theorem nested_append {I K : Word N} (hI : I.length = r) (hK : K.length = r) :
    nested r (I ++ K.reverse) = if I = K then 1 else 0 := by
  induction r generalizing I K with
  | zero => simp [nested, List.length_eq_zero_iff.1 hI, List.length_eq_zero_iff.1 hK]
  | succ r ih =>
    obtain ⟨I, a, rfl⟩ := List.eq_nil_or_concat' I |>.resolve_left (by rintro rfl; simp at hI)
    obtain ⟨K, b, rfl⟩ := List.eq_nil_or_concat' K |>.resolve_left (by rintro rfl; simp at hK)
    obtain rfl : I.length = r := by simpa using hI
    have h₁ := dup_append (single I.length (nested I.length)) I K.reverse a b
    have h₂ := single_append (nested I.length) I K.reverse a
    rw [nested, List.reverse_append, List.append_assoc]
    simp only [List.reverse_singleton, List.singleton_append, h₁, h₂,
      ih rfl (by simpa using hK)]
    by_cases hab : a = b <;> simp [hab]

theorem isNoncrossing_vec_one : IsNoncrossing (2 * r) (vec (1 : LetterMatrix N r)) := by
  refine (isNoncrossing_nested r).congr fun L hL => ?_
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  rw [vec_ofFn, nested_append (by simp) (by simp), Matrix.one_apply]
  simp [List.ofFn_inj]

theorem isNoncrossing_vec_partialProjection {n : ℕ} (hn : n ≤ 2 * r - 1) :
    IsNoncrossing (2 * r) (vec (partialProjection N r n)) := by
  simpa [partialProjection] using
    isNoncrossing_vec_jonesWenzl_mul (c := coefficient N) (o := 0) hn isNoncrossing_vec_one

theorem isNoncrossing_vec_innerProjection :
    IsNoncrossing (2 * (r + 2)) (vec (innerProjection N r)) := by
  simpa [innerProjection] using isNoncrossing_vec_jonesWenzl_mul (r := r + 2) (n := 2 * r + 1)
    (c := innerCoefficient N) (o := 1) (by omega) isNoncrossing_vec_one

theorem IsNoncrossing.closeEnds {n : ℕ} {f : Word N → ℂ} (hn : n ≠ 0)
    (h : IsNoncrossing (n + 1) f) : IsNoncrossing n (General.closeEnds f) := by
  have := h.rotate.lower (i := 1) (by omega)
  exact this

section Difference

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {n : ℕ} {X Y : Word N → ℂ}

theorem isExotic_sub {β : ℂ} (hX : M.IsFixed n X) (hY : IsNoncrossing n Y)
    (h : ∀ f, IsNoncrossing n f → pair n f X = β * pair n f Y) : M.IsExotic n (X - β • Y) where
  fixed := hX.sub ((hY.smul β).isFixed M)
  orth f hf := by
    have := sub_eq_zero.2 (h f hf)
    simpa [pair, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm] using this

theorem dot_eq_pair (n : ℕ) (X Y : Word N → ℂ) : dot n X Y = pair n (fun I => star (X I)) Y :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem mass_sub_of_orth {β : ℝ} (hY : IsNoncrossing n Y)
    (h : ∀ f, IsNoncrossing n f → pair n f X = β * pair n f Y) :
    mass n (X - (β : ℂ) • Y) = mass n X - β ^ 2 * mass n Y := by
  have horth : dot n ((β : ℂ) • Y) (X - (β : ℂ) • Y) = 0 := by
    rw [dot_smul_left, dot_sub_right, dot_smul_right, dot_eq_pair, dot_eq_pair, h _ hY.conj,
      sub_self, mul_zero]
  have hsum := mass_add horth
  rw [add_sub_cancel] at hsum
  have : mass n ((β : ℂ) • Y) = β ^ 2 * mass n Y := by
    simp [mass, Finset.mul_sum, mul_pow]
  linarith

theorem vec_kernelMatrix (s : ℕ) (w : Word N → ℂ) {L : Word N} (hL : L.length = 2 * r) :
    vec (kernelMatrix r (intervalGram s w)) L = gramVector r s w L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  rw [vec_ofFn, gramVector_append w (by simp)]
  rfl

theorem mass_vec (B : LetterMatrix N r) : (mass (2 * r) (vec B) : ℂ) = trace (star B * B) := by
  rw [← dot_self, dot, two_mul, sum_words_add, sum_words_eq_sum_ofFn, trace, Finset.sum_comm,
    ← sum_words_reverse, sum_words_eq_sum_ofFn]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun g _ => by
    rw [vec_ofFn, star_apply]
    exact mul_comm _ _

theorem mass_lower_vec {B : LetterMatrix N (r + 1)}
    (hB : ∀ a, Commute B (letterIs (Fin.last r) a)) :
    mass (2 * r + 1) (lower (2 * r + 1) (vec B)) = mass (2 * (r + 1)) (vec B) := by
  have := pair_vec_eq_pair_merge hB fun L => star (vec B L)
  rw [pair_comm, pair_star_self, pair_comm, ← lower_odd, ← lower_odd] at this
  rw [← funext (star_lower (2 * r + 1) (vec B)), pair_star_self] at this
  exact_mod_cast this.symm

theorem star_closeEnds {n : ℕ} (X : Word N → ℂ) {I : Word N} (hI : I.length = n + 1) :
    star (closeEnds X I) = closeEnds (fun J => star (X J)) I := by
  obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
  rw [closeEnds_cons, closeEnds_cons]

theorem mass_closeEnds_vec {B : LetterMatrix N (r + 2)} (hfirst : ∀ a, Commute B (letterIs 0 a))
    (hlast : ∀ a, Commute B (letterIs (Fin.last (r + 1)) a)) :
    mass (2 * r + 2) (closeEnds (lower (2 * r + 3) (vec B))) = mass (2 * (r + 2)) (vec B) := by
  have := pair_vec_eq_pair_closeEnds hfirst hlast fun L => star (vec B L)
  rw [pair_comm, pair_star_self, pair_comm, ← funext (star_lower (2 * r + 3) (vec B)),
    pair_congr (fun I hI => (star_closeEnds (n := 2 * r + 1) _ hI).symm) fun _ _ => rfl,
    pair_star_self] at this
  exact_mod_cast this.symm

theorem norm_sum_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ S, f i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ S, ∑ j ∈ S, star (f i) * f j := by
  rw [← Finset.sum_mul_sum, ← star_sum, Complex.ofReal_pow]
  exact (Complex.conj_mul' _).symm

theorem sum_gram_comm {ι κ : Type*} (S : Finset ι) (T : Finset κ) (W : ι → κ → ℂ) :
    ∑ I ∈ S, ∑ K ∈ S, ‖∑ J ∈ T, W I J * star (W K J)‖ ^ 2 =
      ∑ J ∈ T, ∑ J' ∈ T, ‖∑ I ∈ S, star (W I J) * W I J'‖ ^ 2 := by
  have : ((∑ I ∈ S, ∑ K ∈ S, ‖∑ J ∈ T, W I J * star (W K J)‖ ^ 2 : ℝ) : ℂ) =
      (∑ J ∈ T, ∑ J' ∈ T, ‖∑ I ∈ S, star (W I J) * W I J'‖ ^ 2 : ℝ) := by
    simp only [Complex.ofReal_sum, norm_sum_sq]
    calc _ = ∑ I ∈ S, ∑ J ∈ T, ∑ J' ∈ T, ∑ K ∈ S,
          star (W I J * star (W K J)) * (W I J' * star (W K J')) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun J _ => Finset.sum_comm
      _ = ∑ J ∈ T, ∑ J' ∈ T, ∑ I ∈ S, ∑ K ∈ S,
          star (W I J * star (W K J)) * (W I J' * star (W K J')) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun J _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun I _ => ?_
          simp only [star_mul', star_star]
          ring
  exact_mod_cast this

variable {s : ℕ} {w : Word N → ℂ}

theorem gramVector_middle (w : Word N → ℂ) {I : Word N} (hI : I.length = r) (K : Word N)
    (a b : Fin N) : gramVector (r + 1) s w (I ++ a :: b :: K) =
      ∑ J ∈ words N s, w (I ++ a :: J) * star (w (K.reverse ++ b :: J)) := by
  have := gramVector_append (s := s) w (I := I ++ [a]) (r := r + 1) (by simp [hI]) (K.reverse ++ [b])
  simpa [intervalGram] using this

theorem lower_gramVector (w : Word N → ℂ) {I : Word N} (hI : I.length = r) (K : Word N)
    (a : Fin N) : lower (2 * r + 1) (gramVector (r + 1) s w) (I ++ a :: K) =
      ∑ J ∈ words N s, w (I ++ a :: J) * star (w (K.reverse ++ a :: J)) := by
  rw [lower_odd, merge_at _ hI, gramVector_middle w hI]

theorem closeEnds_gramVector (w : Word N → ℂ) {I : Word N} (hI : I.length = r)
    (K : Word N) (a b : Fin N) :
    closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w)) (a :: (I ++ b :: K)) =
      ∑ J ∈ words N s, w (a :: (I ++ b :: J)) * star (w (a :: (K.reverse ++ b :: J))) := by
  have := lower_gramVector (s := s) (r := r + 1) w (I := a :: I) (by simp [hI]) (K ++ [a]) b
  rw [closeEnds_cons, show a :: (I ++ b :: K ++ [a]) = a :: I ++ b :: (K ++ [a]) by simp]
  exact this.trans (by simp)

theorem mass_gramVector (w : Word N → ℂ) : mass (2 * r) (gramVector r s w) =
    mass (2 * s) (gramVector s r (MagicUnitary.conjReverse w)) := by
  have h : ∀ {r s} (w : Word N → ℂ), mass (2 * r) (gramVector r s w) =
      ∑ I ∈ words N r, ∑ K ∈ words N r, ‖∑ J ∈ words N s, w (I ++ J) * star (w (K ++ J))‖ ^ 2 :=
    fun {r s} w => by
      rw [mass, two_mul, sum_words_add]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← sum_words_reverse]
      exact Finset.sum_congr rfl fun K _ => by rw [gramVector_append w (mem_words.1 hI)]; rfl
  rw [h, h, sum_gram_comm, ← sum_words_reverse]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← sum_words_reverse]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← sum_words_reverse]
  simp [MagicUnitary.conjReverse]

theorem mass_lower_gramVector (w : Word N → ℂ) :
    mass (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w)) =
      mass (2 * s + 1) (lower (2 * s + 1) (gramVector (s + 1) r (MagicUnitary.conjReverse w))) := by
  have h : ∀ {r s} (w : Word N → ℂ), mass (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w)) =
      ∑ a, ∑ I ∈ words N r, ∑ K ∈ words N r,
        ‖∑ J ∈ words N s, w (I ++ a :: J) * star (w (K ++ a :: J))‖ ^ 2 := fun {r s} w => by
    rw [Finset.sum_comm, mass, show 2 * r + 1 = r + (r + 1) by ring, sum_words_add]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [sum_words_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_words_reverse]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [show r + (r + 1) = 2 * r + 1 by ring, lower_gramVector w (mem_words.1 hI), List.reverse_reverse]
  rw [h, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_gram_comm, ← sum_words_reverse]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← sum_words_reverse]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← sum_words_reverse]
  simp [MagicUnitary.conjReverse]

theorem mass_closeEnds_gramVector (w : Word N → ℂ) :
    mass (2 * r + 2) (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w))) =
      mass (2 * s + 2) (closeEnds (lower (2 * s + 3)
        (gramVector (s + 2) r (MagicUnitary.rotate (MagicUnitary.conjReverse w))))) := by
  have h : ∀ {r s} (w : Word N → ℂ),
      mass (2 * r + 2) (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w))) =
      ∑ a, ∑ b, ∑ I ∈ words N r, ∑ K ∈ words N r,
        ‖∑ J ∈ words N s, w (a :: (I ++ b :: J)) * star (w (a :: (K ++ b :: J)))‖ ^ 2 :=
    fun {r s} w => by
      rw [mass, show 2 * r + 2 = r + (r + 1) + 1 by ring, sum_words_succ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm, sum_words_add]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [sum_words_succ]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← sum_words_reverse]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [closeEnds_gramVector w (mem_words.1 hI), List.reverse_reverse]
  rw [h, h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sum_gram_comm, ← sum_words_reverse]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← sum_words_reverse]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [← sum_words_reverse]
  simp [MagicUnitary.conjReverse, MagicUnitary.rotate]

end Difference

variable {s n : ℕ} {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {w : Word N → ℂ}

theorem letterPart_apply (x : Fin r) (B : LetterMatrix N r) (g h : Fin r → Fin N) :
    letterPart x B g h = if g x = h x then B g h else 0 := by
  simp only [letterPart, Matrix.sum_apply, letterIs, mul_diagonal, diagonal_mul]
  rw [Finset.sum_eq_single (g x) (fun b _ hb => by simp [hb.symm]) (by simp)]
  by_cases h' : g x = h x <;> simp [h', eq_comm]

theorem ofFn_snoc (g : Fin r → Fin N) (a : Fin N) :
    List.ofFn (Fin.snoc (α := fun _ => Fin N) g a) = List.ofFn g ++ [a] := by
  rw [List.ofFn_succ']
  simp

theorem lower_vec_letterPart (B : LetterMatrix N (r + 1)) {L : Word N} (hL : L.length = 2 * r + 1) :
    lower (2 * r + 1) (vec (letterPart (Fin.last r) B)) L = lower (2 * r + 1) (vec B) L := by
  obtain ⟨I, a, K, rfl, hI⟩ : ∃ (I : Word N) (a : Fin N) (K : Word N), L = I ++ a :: K ∧
      I.length = r := ⟨L.take r, L[r], L.drop (r + 1), by simp, by simp; omega⟩
  obtain ⟨g, hg⟩ := exists_ofFn hI
  obtain ⟨h, hh⟩ := exists_ofFn (I := K.reverse) (r := r) (by simp at hL ⊢; omega)
  have hword : I ++ a :: a :: K = List.ofFn (Fin.snoc (α := fun _ => Fin N) g a) ++
      (List.ofFn (Fin.snoc (α := fun _ => Fin N) h a)).reverse := by
    rw [ofFn_snoc, ofFn_snoc]
    simp [hg, hh]
  rw [lower_odd, lower_odd, merge_at _ hI, merge_at _ hI, hword, vec_ofFn, vec_ofFn, letterPart_apply]
  simp

theorem closeEnds_vec_letterPart (B : LetterMatrix N (r + 2)) {L : Word N}
    (hL : L.length = 2 * r + 2) :
    closeEnds (lower (2 * r + 3) (vec (letterPart 0 (letterPart (Fin.last (r + 1)) B)))) L =
      closeEnds (lower (2 * r + 3) (vec B)) L := by
  obtain ⟨b, L, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
  simp only [List.length_cons] at hL
  obtain ⟨I, a, K, rfl, hI⟩ : ∃ (I : Word N) (a : Fin N) (K : Word N), L = I ++ a :: K ∧
      I.length = r := ⟨L.take r, L[r], L.drop (r + 1), by simp, by simp; omega⟩
  obtain ⟨g, hg⟩ := exists_ofFn (I := b :: I) (r := r + 1) (by simp [hI])
  obtain ⟨h, hh⟩ := exists_ofFn (I := b :: K.reverse) (r := r + 1) (by simp at hL ⊢; omega)
  have hg0 : g 0 = b := by
    rw [List.ofFn_succ] at hg
    exact (List.cons.inj hg).1
  have hh0 : h 0 = b := by
    rw [List.ofFn_succ] at hh
    exact (List.cons.inj hh).1
  have hword : b :: I ++ a :: a :: (K ++ [b]) = List.ofFn (Fin.snoc (α := fun _ => Fin N) g a) ++
      (List.ofFn (Fin.snoc (α := fun _ => Fin N) h a)).reverse := by
    rw [ofFn_snoc, ofFn_snoc, hg, hh]
    simp
  rw [closeEnds_cons, closeEnds_cons, show b :: (I ++ a :: K ++ [b]) = b :: I ++ a :: (K ++ [b]) by
    simp, show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd, lower_odd, merge_at _ (by simp [hI]),
    merge_at _ (by simp [hI]), hword, vec_ofFn, vec_ofFn, letterPart_apply, letterPart_apply]
  have : ∀ f : Fin (r + 1) → Fin N, Fin.snoc (α := fun _ => Fin N) f a 0 = f 0 := fun f =>
    Fin.snoc_castSucc (α := fun _ => Fin N) a f 0
  simp [this, hg0, hh0]

theorem mass_congr {H : Type*} [NormedAddCommGroup H] {X Y : Word N → H}
    (h : ∀ L, L.length = n → X L = Y L) : mass n X = mass n Y :=
  Finset.sum_congr rfl fun L hL => by rw [h L (mem_words.1 hL)]

theorem mass_smul (β : ℝ) (Y : Word N → ℂ) : mass n ((β : ℂ) • Y) = β ^ 2 * mass n Y := by
  simp [mass, Finset.mul_sum, mul_pow]

theorem mass_vec_projection {B : LetterMatrix N r} {d : ℝ} (hstar : star B = B) (hB : B * B = B)
    (ht : trace B = d) : mass (2 * r) (vec B) = d := by
  have := mass_vec B
  rw [hstar, hB, ht] at this
  exact_mod_cast this

theorem isExotic_sub_of_closure {X Y : Word N → ℂ} {τ d : ℝ} (hd : d ≠ 0) (hX : M.IsFixed n X)
    (hY : IsNoncrossing n Y) (h : ∀ f, IsNoncrossing n f → ∃ β : ℂ, pair n X f = β * τ ∧
      pair n Y f = β * d) : M.IsExotic n (X - ((τ / d : ℝ) : ℂ) • Y) ∧
        mass n (X - ((τ / d : ℝ) : ℂ) • Y) = mass n X - (τ / d) ^ 2 * mass n Y := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have key : ∀ f, IsNoncrossing n f → pair n f X = ((τ / d : ℝ) : ℂ) * pair n f Y := fun f hf => by
    obtain ⟨β, h₁, h₂⟩ := h f hf
    rw [pair_comm, h₁, pair_comm, h₂]
    push_cast
    field_simp
  exact ⟨isExotic_sub hX hY key, mass_sub_of_orth hY key⟩

theorem lower_sub_smul (i : ℕ) (X Y : Word N → ℂ) (β : ℂ) (I : Word N) :
    lower i (X - β • Y) I = lower i X I - β * lower i Y I := by
  rw [← lowerL_apply, map_sub, map_smul, lowerL_apply, lowerL_apply]
  rfl

theorem isCut_sub {X Y : Word N → ℂ} (hX : IsCut n X) (hY : IsCut n Y) (β : ℂ) :
    IsCut n (X - β • Y) := fun i hi hne I hI => by
  rw [lower_sub_smul, hX i hi hne I hI, hY i hi hne I hI, mul_zero, sub_zero]

theorem trace_kernelMatrix_intervalGram (s : ℕ) (w : Word N → ℂ) :
    trace (kernelMatrix r (intervalGram s w)) = (mass (r + s) w : ℂ) := trace_intervalGram s w

theorem mass_conjReverse (k : ℕ) (w : Word N → ℂ) :
    mass k (MagicUnitary.conjReverse w) = mass k w := by
  rw [mass, ← sum_words_reverse]
  simp [MagicUnitary.conjReverse, mass]

theorem mass_rotate (k : ℕ) (w : Word N → ℂ) : mass k (MagicUnitary.rotate w) = mass k w :=
  sum_words_rotate 1 fun I => ‖w I‖ ^ 2

section Plain

noncomputable def plainDifference (r s : ℕ) (w : Word N → ℂ) : Word N → ℂ :=
  vec (kernelMatrix r (intervalGram s w)) -
    ((mass (r + s) w / dimension (N : ℝ) r : ℝ) : ℂ) • vec (partialProjection N r (2 * r - 1))

theorem isFixed_vec_intervalGram (hw : M.IsFixed (r + s) w) :
    M.IsFixed (2 * r) (vec (kernelMatrix r (intervalGram s w))) :=
  hw.gramVector.congr fun _ hL => vec_kernelMatrix s w hL

theorem plainDifference_spec (hN : 4 ≤ N) (hw : M.IsFixed (r + s) w)
    (hkilled : IsKilled (2 * r - 1) (r + s) w) :
    M.IsExotic (2 * r) (plainDifference r s w) ∧ IsCut (2 * r) (plainDifference r s w) ∧
      mass (2 * r) (plainDifference r s w) = mass (2 * r) (gramVector r s w) -
        mass (r + s) w ^ 2 / dimension (N : ℝ) r := by
  have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) r
  have hleft := fun i (hi : i < 2 * r - 1) => generator_mul_intervalGram hkilled hi
  have hcut : IsCut (2 * r) (vec (kernelMatrix r (intervalGram s w))) := isCut_vec hleft
    fun i hi => mul_generator_eq_zero (star_kernelMatrix_intervalGram s w) (hleft i hi)
  have hcut' : IsCut (2 * r) (vec (partialProjection N r (2 * r - 1))) := isCut_vec
    (fun i hi => generator_mul_partialProjection hN le_rfl hi)
    fun i hi => mul_generator_eq_zero (star_partialProjection _)
      (generator_mul_partialProjection hN le_rfl hi)
  obtain ⟨hexotic, hmass⟩ := isExotic_sub_of_closure (τ := mass (r + s) w) hd.ne'
    (isFixed_vec_intervalGram hw) (isNoncrossing_vec_partialProjection le_rfl) fun f hf => by
      obtain ⟨β, hβ⟩ := hf.exists_pair_eq_closure
      exact ⟨β, by rw [hβ _ hcut, closure_vec, trace_kernelMatrix_intervalGram],
        by rw [hβ _ hcut', closure_vec, trace_projection hN]⟩
  refine ⟨hexotic, isCut_sub hcut hcut' _, ?_⟩
  rw [plainDifference, hmass, mass_congr fun L hL => vec_kernelMatrix s w hL, mass_vec_projection
    (star_partialProjection _) (partialProjection_mul_self hN le_rfl) (trace_projection hN r)]
  field_simp

theorem gramVector_eq (hN : 4 ≤ N) (hkilled : IsKilled (2 * r - 1) (r + s) w)
    (hfree : IsNoncrossing (2 * r) (gramVector r s w)) {L : Word N} (hL : L.length = 2 * r) :
    gramVector r s w L = ((mass (r + s) w / dimension (N : ℝ) r : ℝ) : ℂ) *
      vec (partialProjection N r (2 * r - 1)) L := by
  rw [← vec_kernelMatrix s w hL, intervalGram_eq hN hfree hkilled, vec_smul _ _ hL]
  rfl

theorem mass_gramVector_eq (hN : 4 ≤ N) (hkilled : IsKilled (2 * r - 1) (r + s) w)
    (hfree : IsNoncrossing (2 * r) (gramVector r s w)) :
    mass (2 * r) (gramVector r s w) = mass (r + s) w ^ 2 / dimension (N : ℝ) r := by
  have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) r
  rw [mass_congr (Y := ((mass (r + s) w / dimension (N : ℝ) r : ℝ) : ℂ) • _)
    fun L hL => gramVector_eq hN hkilled hfree hL, mass_smul, mass_vec_projection
    (star_partialProjection _) (partialProjection_mul_self hN le_rfl) (trace_projection hN r)]
  field_simp

end Plain

section Ended

noncomputable def endedDifference (r s : ℕ) (w : Word N → ℂ) : Word N → ℂ :=
  lower (2 * r + 1) (vec (kernelMatrix (r + 1) (intervalGram s w))) -
    ((mass (r + 1 + s) w / (N * endedDimension (N : ℝ) r) : ℝ) : ℂ) •
      lower (2 * r + 1) (vec (partialProjection N (r + 1) (2 * r)))

theorem endedDifference_spec (hN : 4 ≤ N) (hw : M.IsFixed (r + 1 + s) w)
    (hkilled : IsKilled (2 * (r + 1) - 1) (r + 1 + s) w) :
    M.IsExotic (2 * r + 1) (endedDifference r s w) ∧
      IsCut (2 * r + 1) (endedDifference r s w) ∧
        mass (2 * r + 1) (endedDifference r s w) =
          mass (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w)) -
            mass (r + 1 + s) w ^ 2 / (N * endedDimension (N : ℝ) r) := by
  have hl := endedDimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) r
  have hd : 0 < N * endedDimension (N : ℝ) r := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hleft := fun i (hi : i < 2 * r) =>
    generator_mul_intervalGram hkilled (show i < 2 * (r + 1) - 1 by omega)
  have hleft' := fun i (hi : i < 2 * r) =>
    generator_mul_partialProjection (r := r + 1) hN (by omega) hi
  have hcut := isCut_merge_vec hleft fun i hi =>
    mul_generator_eq_zero (star_kernelMatrix_intervalGram s w) (hleft i hi)
  have hcut' := isCut_merge_vec hleft' fun i hi =>
    mul_generator_eq_zero (star_partialProjection _) (hleft' i hi)
  have hfixed : M.IsFixed (2 * r + 1)
      (lower (2 * r + 1) (vec (kernelMatrix (r + 1) (intervalGram s w)))) := by
    rw [lower_odd]
    exact MagicUnitary.IsFixed.merge (by omega) (isFixed_vec_intervalGram hw)
  have hfree : IsNoncrossing (2 * r + 1)
      (lower (2 * r + 1) (vec (partialProjection N (r + 1) (2 * r)))) :=
    (isNoncrossing_vec_partialProjection (r := r + 1) (by omega)).lower (by omega)
  obtain ⟨hexotic, hmass⟩ := isExotic_sub_of_closure (τ := mass (r + 1 + s) w) hd.ne' hfixed hfree
    fun f hf => by
      obtain ⟨β, hβ⟩ := hf.exists_pair_eq_closure
      exact ⟨β, by rw [hβ _ hcut, ← trace_kernelMatrix_intervalGram, ← closure_vec]; rfl,
        by rw [hβ _ hcut', ← trace_endedProjection hN, ← closure_vec]; rfl⟩
  refine ⟨hexotic, isCut_sub hcut hcut' _, ?_⟩
  rw [endedDifference, hmass, mass_congr fun L hL => lower_congr (m := 2 * r + 1) (by omega)
    (fun J hJ => vec_kernelMatrix s w hJ) hL, mass_lower_vec
    (commute_partialProjection_letterIs _ (by omega) le_rfl), mass_vec_projection
    (star_partialProjection _) (partialProjection_mul_self hN (by omega))
    (trace_endedProjection hN r)]
  field_simp

theorem lower_gramVector_eq (hN : 4 ≤ N) (hkilled : IsKilled (2 * (r + 1) - 1) (r + 1 + s) w)
    (hfree : IsNoncrossing (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w))) {L : Word N}
    (hL : L.length = 2 * r + 1) : lower (2 * r + 1) (gramVector (r + 1) s w) L =
      ((mass (r + 1 + s) w / (N * endedDimension (N : ℝ) r) : ℝ) : ℂ) *
        lower (2 * r + 1) (vec (partialProjection N (r + 1) (2 * r))) L := by
  rw [lower_odd] at hfree
  rw [← lower_congr (m := 2 * r + 1) (by omega) (fun J hJ => vec_kernelMatrix s w hJ) hL,
    ← lower_vec_letterPart _ hL, letterPart_intervalGram_eq hN hfree hkilled,
    lower_congr (m := 2 * r + 1) (by omega) (fun J hJ => vec_smul _ _ hJ) hL]
  exact lower_smul _ _ _ _

theorem mass_lower_gramVector_eq (hN : 4 ≤ N)
    (hkilled : IsKilled (2 * (r + 1) - 1) (r + 1 + s) w)
    (hfree : IsNoncrossing (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w))) :
    mass (2 * r + 1) (lower (2 * r + 1) (gramVector (r + 1) s w)) =
      mass (r + 1 + s) w ^ 2 / (N * endedDimension (N : ℝ) r) := by
  have hl := endedDimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) r
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [mass_congr (Y := ((mass (r + 1 + s) w / (N * endedDimension (N : ℝ) r) : ℝ) : ℂ) • _)
    fun L hL => lower_gramVector_eq hN hkilled hfree hL, mass_smul, mass_lower_vec
    (commute_partialProjection_letterIs _ (by omega) le_rfl), mass_vec_projection
    (star_partialProjection _) (partialProjection_mul_self hN (by omega))
    (trace_endedProjection hN r)]
  field_simp

end Ended

section Inner

noncomputable def innerDifference (r s : ℕ) (w : Word N → ℂ) : Word N → ℂ :=
  closeEnds (lower (2 * r + 3) (vec (kernelMatrix (r + 2) (intervalGram s w)))) -
    ((mass (r + 2 + s) w / (N * dimension (N : ℝ) (r + 1)) : ℝ) : ℂ) •
      closeEnds (lower (2 * r + 3) (vec (innerProjection N r)))

theorem closeEnds_congr {X Y : Word N → ℂ} (h : ∀ L, L.length = n + 1 → X L = Y L) {L : Word N}
    (hL : L.length = n) (hn : n ≠ 0) : closeEnds X L = closeEnds Y L := by
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
  rw [closeEnds_cons, closeEnds_cons, h _ (by simp at hL ⊢; omega)]

theorem closeEnds_gram_congr (s : ℕ) (w : Word N → ℂ) {L : Word N} (hL : L.length = 2 * r + 2) :
    closeEnds (lower (2 * r + 3) (vec (kernelMatrix (r + 2) (intervalGram s w)))) L =
      closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w)) L :=
  closeEnds_congr (fun J hJ => lower_congr (m := 2 * r + 3) (by omega)
    (fun K hK => vec_kernelMatrix s w (by omega)) hJ) hL (by omega)

theorem innerDifference_spec (hN : 4 ≤ N) (hw : M.IsFixed (r + 2 + s) w)
    (hkilled : IsKilled (2 * (r + 2) - 1) (r + 2 + s) w) :
    M.IsExotic (2 * r + 2) (innerDifference r s w) ∧
      IsDoubleCut (2 * r + 2) (innerDifference r s w) ∧
        mass (2 * r + 2) (innerDifference r s w) =
          mass (2 * r + 2) (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w))) -
            mass (r + 2 + s) w ^ 2 / (N * dimension (N : ℝ) (r + 1)) := by
  have hl := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) (r + 1)
  have hd : 0 < N * dimension (N : ℝ) (r + 1) := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hcut := isDoubleCut_closeEnds (star_kernelMatrix_intervalGram s w) fun i hi =>
    generator_mul_intervalGram hkilled (show i + 1 < 2 * (r + 2) - 1 by omega)
  have hcut' := isDoubleCut_closeEnds star_innerProjection fun i hi =>
    generator_mul_innerProjection (N := N) (r := r) hN hi
  have hfixed : M.IsFixed (2 * r + 2)
      (closeEnds (lower (2 * r + 3) (vec (kernelMatrix (r + 2) (intervalGram s w))))) := by
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd]
    exact MagicUnitary.IsFixed.merge (by omega) (MagicUnitary.IsFixed.rotate
      (MagicUnitary.IsFixed.merge (k := 2 * r + 3) (by omega) (isFixed_vec_intervalGram hw)))
  have hfree : IsNoncrossing (2 * r + 2)
      (closeEnds (lower (2 * r + 3) (vec (innerProjection N r)))) := by
    have : IsNoncrossing (2 * r + 2 + 1) (lower (2 * r + 3) (vec (innerProjection N r))) :=
      (isNoncrossing_vec_innerProjection (r := r)).lower (k := 2 * r + 3) (by omega)
    exact this.closeEnds (by omega)
  obtain ⟨hexotic, hmass⟩ := isExotic_sub_of_closure (τ := mass (r + 2 + s) w) hd.ne' hfixed hfree
    fun f hf => by
      obtain ⟨β, hβ⟩ := hf.exists_pair_eq_closure_lower (by omega)
      exact ⟨β, by
        rw [hβ _ hcut, ← trace_kernelMatrix_intervalGram, ← closure_closeEnds]; rfl,
        by rw [hβ _ hcut', ← trace_innerProjection hN, ← closure_closeEnds]; rfl⟩
  refine ⟨hexotic, fun i hi h0 him I hI => ?_, ?_⟩
  · rw [innerDifference, lower_sub_smul, hcut i hi h0 him I hI, hcut' i hi h0 him I hI, mul_zero,
      sub_zero]
  · rw [innerDifference, hmass, mass_congr fun L hL => closeEnds_gram_congr s w hL,
      mass_closeEnds_vec (commute_innerProjection_letterIs (.inl rfl))
        (commute_innerProjection_letterIs (.inr rfl)), mass_vec_projection star_innerProjection
      (innerProjection_mul_self hN) (trace_innerProjection hN r)]
    field_simp

theorem closeEnds_gramVector_eq (hN : 4 ≤ N)
    (hkilled : IsKilled (2 * (r + 2) - 1) (r + 2 + s) w) (hfree : IsNoncrossing (2 * r + 2)
      (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w)))) {L : Word N}
    (hL : L.length = 2 * r + 2) : closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w)) L =
      ((mass (r + 2 + s) w / (N * dimension (N : ℝ) (r + 1)) : ℝ) : ℂ) *
        closeEnds (lower (2 * r + 3) (vec (innerProjection N r))) L := by
  rw [show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd] at hfree
  rw [← closeEnds_gram_congr s w hL, ← closeEnds_vec_letterPart _ hL,
    bothParts_intervalGram_eq hN hfree hkilled]
  have := closeEnds_congr (n := 2 * r + 2) (fun J hJ => lower_congr (m := 2 * r + 3)
    (i := 2 * r + 3) (by omega) (fun K hK => vec_smul
      ((mass (r + 2 + s) w / (N * dimension (N : ℝ) (r + 1)) : ℝ) : ℂ) (innerProjection N r)
        (by omega)) hJ) hL (by omega)
  refine this.trans ?_
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < L.length)
  rw [closeEnds_cons, closeEnds_cons]
  exact lower_smul _ _ _ _

theorem mass_closeEnds_gramVector_eq (hN : 4 ≤ N)
    (hkilled : IsKilled (2 * (r + 2) - 1) (r + 2 + s) w) (hfree : IsNoncrossing (2 * r + 2)
      (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w)))) :
    mass (2 * r + 2) (closeEnds (lower (2 * r + 3) (gramVector (r + 2) s w))) =
      mass (r + 2 + s) w ^ 2 / (N * dimension (N : ℝ) (r + 1)) := by
  have hl := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) (r + 1)
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [mass_congr (Y := ((mass (r + 2 + s) w / (N * dimension (N : ℝ) (r + 1)) : ℝ) : ℂ) • _)
    fun L hL => closeEnds_gramVector_eq hN hkilled hfree hL, mass_smul, mass_closeEnds_vec
    (commute_innerProjection_letterIs (.inl rfl)) (commute_innerProjection_letterIs (.inr rfl)),
    mass_vec_projection star_innerProjection (innerProjection_mul_self hN)
    (trace_innerProjection hN r)]
  field_simp

end Inner

section Rotation

variable {c j p q : ℕ} {z : Word N → ℂ}

theorem eq_or_of_modEq {i : ℕ} (hi : i < 2 * n) (hc : c < n) (h : i ≡ c [MOD n]) :
    i = c ∨ i = n + c := by
  have hlt : i / n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hmod : i % n = c := Eq.trans h (Nat.mod_eq_of_lt hc)
  have := Nat.div_add_mod i n
  interval_cases i / n <;> omega

theorem lower_succ_rotate {i : ℕ} (a : Fin N) {I : Word N} (hi : i < 2 * I.length + 1) :
    lower (i + 2) (MagicUnitary.rotate z) (a :: I) = lower i z (I ++ [a]) := by
  rw [lower_append_right _ hi]
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · rw [show 2 * x + 2 = 2 * (x + 1) by ring, lower_even, lower_even, cap_cons]
    simp [MagicUnitary.rotate]
  · rw [show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by ring, lower_odd, lower_odd, merge_cons]
    simp [MagicUnitary.rotate]

structure IsCyclic (n c : ℕ) (z : Word N → ℂ) : Prop where
  inner : ∀ i < 2 * n - 1, ¬ i ≡ c [MOD n] → ∀ I, I.length + 1 = n → lower i z I = 0
  ends : ¬ 2 * n - 1 ≡ c [MOD n] → ∀ I, I.length + 1 = n → closeEnds z I = 0

theorem IsCyclic.rotate (hn : 2 ≤ n) (h : IsCyclic n c z) : IsCyclic n (c + 2) (MagicUnitary.rotate z) where
  inner i hi hic I hI := by
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    simp only [List.length_cons] at hI
    obtain _ | _ | i := i
    · have hmod : ¬ 2 * n - 2 ≡ c [MOD n] := fun h' => hic <| by
        have := h'.add_right 2
        rw [show 2 * n - 2 + 2 = 0 + n + n by omega] at this
        exact (Nat.add_modEq_right.trans Nat.add_modEq_right).symm.trans this
      have := h.inner _ (by omega) hmod (a :: I) (by simpa using hI)
      have happend := cap_append z (a :: I) []
      rw [show 2 * n - 2 = 2 * (a :: I).length by simp; omega, lower_even] at this
      rw [List.append_nil, this] at happend
      rw [← mul_zero 2, lower_even, cap_zero, happend]
      simp [MagicUnitary.rotate]
    · have hmod : ¬ 2 * n - 1 ≡ c [MOD n] := fun h' => hic <| by
        have := h'.add_right 2
        rw [show 2 * n - 1 + 2 = 1 + n + n by omega] at this
        exact (Nat.add_modEq_right.trans Nat.add_modEq_right).symm.trans this
      exact h.ends hmod (a :: I) (by simpa using hI)
    · rw [lower_succ_rotate _ (by omega)]
      exact h.inner i (by omega) (fun h' => hic (h'.add_right 2)) _ (by simpa using hI)
  ends hnc I hI := by
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    simp only [List.length_cons] at hI
    have hmod : ¬ 2 * n - 3 ≡ c [MOD n] := fun h' => hnc <| by
      have := h'.add_right 2
      rwa [show 2 * n - 3 + 2 = 2 * n - 1 by omega] at this
    have := h.inner _ (by omega) hmod (I ++ [a]) (by simpa using hI)
    rw [show 2 * n - 3 = 2 * I.length + 1 by omega, lower_odd, merge_append] at this
    rw [closeEnds_cons]
    simpa [MagicUnitary.rotate] using this

theorem IsCyclic.iterate (hn : 2 ≤ n) (h : IsCyclic n c z) (j : ℕ) :
    IsCyclic n (c + 2 * j) (MagicUnitary.rotate^[j] z) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.rotate hn

theorem IsCyclic.congr {c' : ℕ} (hc : c ≡ c' [MOD n]) (h : IsCyclic n c z) : IsCyclic n c' z :=
  ⟨fun i hi hic => h.inner i hi fun h' => hic (h'.trans hc),
    fun hic => h.ends fun h' => hic (h'.trans hc)⟩

theorem IsCyclic.isTwoCut (hz : M.IsExotic (p + 1 + q + 1) z)
    (h : IsCyclic (p + 1 + q + 1) p z) : M.IsTwoCut p q z where
  exotic := hz
  first i hi hip I hI := h.inner i (by omega)
    (fun h' => by have := eq_or_of_modEq (by omega) (by omega) h'; omega) I (by omega)
  second j hj hjq I hI := h.inner _ (by omega)
    (fun h' => by have := eq_or_of_modEq (by omega) (by omega) h'; omega) I (by omega)

theorem isCyclic_of_isCut (h : IsCut n z) : IsCyclic n (n - 1) z where
  inner i hi hic I hI := h i hi (fun h' => hic (by rw [← h']; rfl)) I hI
  ends hnc I hI := absurd (by
    rw [show 2 * n - 1 = n - 1 + n by omega]
    exact Nat.add_modEq_right) hnc

theorem isCyclic_innerDifference (hN : 4 ≤ N) (s : ℕ) {w : Word N → ℂ}
    (hkilled : IsKilled (2 * (r + 2) - 1) (r + 2 + s) w)
    (h : IsDoubleCut (2 * r + 2) (innerDifference r s w)) :
    IsCyclic (2 * r + 2) 0 (innerDifference r s w) where
  inner i hi hic := h i hi (fun h0 => hic (by rw [h0])) fun h0 => hic (by
    rw [h0]
    simp)
  ends _ I hI := by
    have key : ∀ B : LetterMatrix N (r + 2), star B = B → generator N (r + 2) 1 * B = 0 →
        closeEnds (closeEnds (lower (2 * r + 3) (vec B))) I = 0 := fun B hstar hkill => by
      obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
      simp only [List.length_cons] at hI
      have hmerge := merge_append (lower (2 * r + 3) (vec B)) (a :: I) [] a
      have hzero : lower (2 * (2 * r + 1) + 1) (lower (2 * r + 3) (vec B)) (a :: I ++ [a]) = 0 := by
        rw [← lower_lower (by omega)]
        refine lower_eq_zero (m := 2 * r + 2) (by omega) (fun J hJ => ?_) (by simp; omega)
        have := lower_vec' (by omega) (mul_generator_eq_zero hstar hkill) (L := J) (by omega)
        rwa [show 2 * (2 * (r + 2)) - 2 - 1 = 2 * (2 * r + 1) + 1 + 2 by omega] at this
      rw [lower_odd, show 2 * r + 1 = (a :: I).length by simp; omega, hmerge] at hzero
      rw [closeEnds_cons, closeEnds_cons]
      simpa using hzero
    have h₁ := key _ (star_kernelMatrix_intervalGram s w)
      (generator_mul_intervalGram hkilled (by omega))
    have h₂ := key _ star_innerProjection
      (generator_mul_innerProjection (N := N) (r := r) hN (i := 0) (by omega))
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < I.length)
    rw [closeEnds_cons] at h₁ h₂ ⊢
    rw [innerDifference, Pi.sub_apply, Pi.smul_apply, h₁, h₂, smul_zero, sub_zero]

theorem MagicUnitary.IsTwoCut.conjReverse (hz : M.IsTwoCut p q z) :
    M.IsTwoCut q p (MagicUnitary.conjReverse z) := by
  have key : ∀ i < 2 * (p + 1 + q + 1) - 1, ∀ I : Word N, I.length = p + 1 + q →
      lower i (MagicUnitary.conjReverse z) I =
        star (lower (2 * (p + 1 + q + 1) - 2 - i) z I.reverse) := fun i hi I hI => by
    rw [lower_reverse hi _ (by simp; omega), List.reverse_reverse, star_lower]
    rfl
  refine ⟨by convert hz.exotic.conjReverse using 1; omega, fun i hi hiq I hI => ?_,
    fun j hj hjp I hI => ?_⟩
  · have := hz.second (2 * q - i) (by omega) (by omega) I.reverse (by simp; omega)
    rw [key i (by omega) I (by omega), show 2 * (p + 1 + q + 1) - 2 - i =
      2 * (p + 1) + (2 * q - i) by omega, this, star_zero]
  · have := hz.first (2 * p - j) (by omega) (by omega) I.reverse (by simp; omega)
    rw [key _ (by omega) I (by omega), show 2 * (p + 1 + q + 1) - 2 - (2 * (q + 1) + j) =
      2 * p - j by omega, this, star_zero]

theorem isExotic_iterate (hz : M.IsExotic n z) (j : ℕ) : M.IsExotic n (MagicUnitary.rotate^[j] z) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.rotate

theorem mass_iterate (j : ℕ) (z : Word N → ℂ) : mass n (MagicUnitary.rotate^[j] z) = mass n z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', mass_rotate, ih]

end Rotation

end MaxQSub.General
