import MaxQSub.General.Pattern
import MaxQSub.General.JonesWenzl
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace MaxQSub.General

open Matrix Function

variable {N r : ℕ}

theorem exists_ofFn {I : Word N} (h : I.length = r) : ∃ g : Fin r → Fin N, List.ofFn g = I := by
  subst h
  exact ⟨I.get, List.ofFn_get I⟩

theorem sum_words_eq_sum_ofFn {E : Type*} [AddCommMonoid E] (r : ℕ) (f : Word N → E) :
    ∑ I ∈ words N r, f I = ∑ g : Fin r → Fin N, f (List.ofFn g) := by
  refine (Finset.sum_bij (fun g _ => List.ofFn g) (by simp [mem_words])
    (fun g _ g' _ h => List.ofFn_injective h) (fun I hI => ?_) fun _ _ => rfl).symm
  obtain ⟨g, hg⟩ := exists_ofFn (mem_words.1 hI)
  exact ⟨g, Finset.mem_univ _, hg⟩

theorem ofFn_update (g : Fin r → Fin N) (x : Fin r) (a : Fin N) :
    List.ofFn (update g x a) = (List.ofFn g).take x ++ a :: (List.ofFn g).drop (x + 1) := by
  have : List.ofFn (update g x a) = (List.ofFn g).set x a := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, List.getElem_set, update_apply, Fin.ext_iff, eq_comm]
  rw [this, List.set_eq_take_append_cons_drop, ite_eq_left (by simp)]

theorem capFree_iff {x : ℕ} (hx : x < r) (v : Word N → ℂ) :
    CapFree r x v ↔ forget ⟨x, hx⟩ *ᵥ (fun g => v (List.ofFn g)) = 0 := by
  have key : ∀ g : Fin r → Fin N, (forget ⟨x, hx⟩ *ᵥ fun g => v (List.ofFn g)) g =
      cap x v ((List.ofFn g).take x ++ (List.ofFn g).drop (x + 1)) := fun g => by
    have := cap_append v ((List.ofFn g).take x) ((List.ofFn g).drop (x + 1))
    rw [List.length_take, List.length_ofFn, min_eq_left hx.le] at this
    rw [this, mulVec, dotProduct]
    simp only [forget_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [← ofFn_update g ⟨x, hx⟩]
  refine ⟨fun h => funext fun g => ?_, fun h I hI => ?_⟩
  · rw [key, h _ (by simp; omega), Pi.zero_apply]
  · rcases isEmpty_or_nonempty (Fin N) with hN | ⟨⟨a⟩⟩
    · have := cap_append v (I.take x) (I.drop x)
      rwa [List.take_append_drop, List.length_take, min_eq_left (by omega),
        Finset.univ_eq_empty, Finset.sum_empty] at this
    · obtain ⟨g, hg⟩ := exists_ofFn (I := I.take x ++ a :: I.drop x) (r := r) (by simp; omega)
      have := (key g).symm.trans (congrFun h g)
      have hlen : (I.take x).length = x := by simp; omega
      rw [hg, List.take_left' hlen, ← List.singleton_append, ← List.append_assoc,
        List.drop_left' (by simp; omega), List.take_append_drop] at this
      exact this

theorem mergeFree_iff {x : ℕ} (hx : x + 1 < r) (v : Word N → ℂ) :
    MergeFree r x v ↔
      same ⟨x, by omega⟩ ⟨x + 1, hx⟩ *ᵥ (fun g => v (List.ofFn g)) = 0 := by
  have key : ∀ I : Word N, I.length + 1 = r → ∃ P Q : Word N, ∃ a, I = P ++ a :: Q ∧
      P.length = x := fun I hI => ⟨I.take x, I.drop (x + 1), I[x], by simp, by simp; omega⟩
  refine ⟨fun h => funext fun g => ?_, fun h I hI => ?_⟩
  · simp only [same, mulVec_diagonal, Pi.zero_apply, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro hg
    have hsplit : List.ofFn g = (List.ofFn g).take x ++ g ⟨x, by omega⟩ :: g ⟨x, by omega⟩ ::
        (List.ofFn g).drop (x + 2) := by
      conv_lhs => rw [← List.take_append_drop x (List.ofFn g),
        List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
      simp [hg]
    have := merge_append v ((List.ofFn g).take x) ((List.ofFn g).drop (x + 2)) (g ⟨x, by omega⟩)
    rw [← hsplit, List.length_take, List.length_ofFn, min_eq_left (by omega)] at this
    rw [← this]
    exact h _ (by simp; omega)
  · obtain ⟨P, Q, a, rfl, rfl⟩ := key I hI
    rw [merge_append]
    simp only [List.length_append, List.length_cons] at hI
    obtain ⟨g, hg⟩ := exists_ofFn (I := P ++ a :: a :: Q) (r := r) (by simp; omega)
    have hget : ∀ i (hi : i < r), g ⟨i, hi⟩ = (P ++ a :: a :: Q)[i]'(by simp; omega) :=
      fun i hi => by simp [← hg]
    have := congrFun h g
    simpa [same, mulVec_diagonal, hget, hg] using this

theorem lower_eq_zero_iff {i : ℕ} (hi : i < 2 * r - 1) (v : Word N → ℂ) :
    (∀ I, I.length + 1 = r → lower i v I = 0) ↔
      generator N r i *ᵥ (fun g => v (List.ofFn g)) = 0 := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simp only [lower_even, generator_even (show x < r by omega)]
    exact capFree_iff (by omega) v
  · simp only [lower_odd, generator_odd (show x + 1 < r by omega)]
    exact mergeFree_iff (by omega) v

theorem isHighest_iff_lower (v : Word N → ℂ) : IsHighest r v ↔
    ∀ i < 2 * r - 1, ∀ I, I.length + 1 = r → lower i v I = 0 := by
  refine ⟨fun h i hi => ?_, fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
    · simpa only [CapFree, lower_even] using h.capFree x (by omega)
    · simpa only [MergeFree, lower_odd] using h.mergeFree x (by omega)
  · simpa only [CapFree, lower_even] using h (2 * x) (by omega)
  · simpa only [MergeFree, lower_odd] using h (2 * x + 1) (by omega)

theorem isHighest_iff (hN : 4 ≤ N) (v : Word N → ℂ) : IsHighest r v ↔
    partialProjection N r (2 * r - 1) *ᵥ (fun g => v (List.ofFn g)) = fun g => v (List.ofFn g) := by
  rw [isHighest_iff_lower]
  refine ⟨fun h => ?_, fun h i hi => ?_⟩
  · have kills : ∀ i < 2 * r - 1, generator N r i *
        (of fun g _ => v (List.ofFn g) : LetterMatrix N r) = 0 := fun i hi => by
      ext g _
      exact congrFun ((lower_eq_zero_iff hi v).1 (h i hi)) g
    exact funext fun g => congrFun (congrFun (partialProjection_mul kills) g) g
  · rw [lower_eq_zero_iff hi, ← h, mulVec_mulVec, generator_mul_partialProjection hN le_rfl hi,
      zero_mulVec]

def IsCut (m : ℕ) (X : Word N → ℂ) : Prop :=
  ∀ i < 2 * m - 1, i + 1 ≠ m → ∀ I, I.length + 1 = m → lower i X I = 0

def closure : ℕ → (Word N → ℂ) → ℂ
  | 0, X => X []
  | m + 1, X => closure m (lower m X)

theorem isCut_lower {m : ℕ} {X : Word N → ℂ}
    (hX : ∀ i < 2 * m + 1, i + 1 < m ∨ m + 2 ≤ i → ∀ I, I.length = m → lower i X I = 0) :
    IsCut m (lower m X) := by
  intro i hi him I hI
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hI : I.length = m := by omega
  rcases Nat.lt_or_ge i m with h | h
  · obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [lower_lower (by omega)]
    exact lower_eq_zero (by omega) (hX i (by omega) (by omega)) hI
  · rw [← lower_lower (by omega)]
    exact lower_eq_zero (by omega) (hX (i + 2) (by omega) (by omega)) hI

theorem IsNoncrossing.exists_pair_eq_closure {m : ℕ} {Z : Word N → ℂ} (h : IsNoncrossing m Z) :
    ∃ β : ℂ, ∀ X, IsCut m X → pair m X Z = β * closure m X := by
  have step : ∀ {k i : ℕ} {Z : Word N → ℂ}, i < 2 * k + 1 →
      (∃ β : ℂ, ∀ X, IsCut k X → pair k X Z = β * closure k X) →
      ∃ β : ℂ, ∀ X, IsCut (k + 1) X → pair k (lower i X) Z = β * closure (k + 1) X := by
    rintro k i Z hi ⟨β, hβ⟩
    by_cases hik : i = k
    · subst hik
      exact ⟨β, fun X hX => hβ _ (isCut_lower fun j hj hjk I hI =>
        hX j (by omega) (by omega) I (by omega))⟩
    · refine ⟨0, fun X hX => ?_⟩
      rw [zero_mul, ← pair_zero_left k Z]
      exact pair_congr (fun I hI => hX i (by omega) (by omega) I (by omega)) fun _ _ => rfl
  induction h with
  | unit => exact ⟨1, fun X _ => by simp [pair, sum_words_zero, closure]⟩
  | zero => exact ⟨0, fun X _ => by simp [pair]⟩
  | @single k x z hx _ ih =>
    simpa only [pair_single hx, lower_even] using step (i := 2 * x) (by omega) ih
  | @dup k x z hx _ ih =>
    simpa only [pair_dup hx, lower_odd] using step (i := 2 * x + 1) (by omega) ih
  | add _ _ h h' =>
    obtain ⟨β, hβ⟩ := h
    obtain ⟨γ, hγ⟩ := h'
    refine ⟨β + γ, fun X hX => ?_⟩
    rw [add_mul, ← hβ X hX, ← hγ X hX]
    simp [pair, mul_add, Finset.sum_add_distrib]
  | smul c _ h =>
    obtain ⟨β, hβ⟩ := h
    refine ⟨c * β, fun X hX => ?_⟩
    rw [mul_assoc, ← hβ X hX]
    simp [pair, Finset.mul_sum, mul_left_comm]
  | congr _ hz h =>
    obtain ⟨β, hβ⟩ := h
    exact ⟨β, fun X hX => (pair_congr (fun _ _ => rfl) hz).trans (hβ X hX)⟩

theorem closure_two_mul (n : ℕ) (X : Word N → ℂ) :
    closure (2 * n) X = ∑ J ∈ words N n, X (J ++ J.reverse) := by
  induction n generalizing X with
  | zero => simp [closure, sum_words_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, closure, closure, ih, lower_even, lower_odd,
      MagicUnitary.sum_words_snoc]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have := cap_append (merge n X) J J.reverse
    rw [mem_words.1 hJ] at this
    rw [this]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := merge_append X J J.reverse a
    rw [mem_words.1 hJ] at this
    simp [this]

def turnback (a : ℕ) {E : Type*} [AddCommGroup E] : ℕ → (Word N → E) → Word N → E
  | 0, z => z
  | s + 1, z => cap a (merge a (turnback (a + 1) s z))

theorem turnback_append {E : Type*} [AddCommGroup E] (s : ℕ) (z : Word N → E) (I K : Word N) :
    turnback I.length s z (I ++ K) = ∑ J ∈ words N s, z (I ++ J ++ (J.reverse ++ K)) := by
  induction s generalizing I K with
  | zero => simp [turnback, sum_words_zero]
  | succ s ih =>
    rw [turnback, cap_append, sum_words_succ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [merge_append]
    simpa using ih (I ++ [a]) (a :: K)

theorem MagicUnitary.IsFixed.turnback {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A}
    {a b s : ℕ} {z : Word N → ℂ} (h : M.IsFixed (a + 2 * s + b) z) :
    M.IsFixed (a + b) (General.turnback a s z) := by
  induction s generalizing a b with
  | zero => simpa [General.turnback] using h
  | succ s ih =>
    have := ih (a := a + 1) (b := b + 1) (by convert h using 1; ring)
    rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring] at this
    exact (this.merge (by omega)).cap (by omega)

def extend (u : (Fin r → Fin N) → ℂ) : Word N → ℂ := fun I =>
  if h : I.length = r then u fun i => I[i] else 0

@[simp] theorem extend_ofFn (u : (Fin r → Fin N) → ℂ) (g : Fin r → Fin N) :
    extend u (List.ofFn g) = u g := by simp [extend]

def vec (A : LetterMatrix N r) : Word N → ℂ := fun L =>
  extend (fun g => extend (A g) (L.drop r).reverse) (L.take r)

theorem vec_ofFn (A : LetterMatrix N r) (g h : Fin r → Fin N) :
    vec A (List.ofFn g ++ (List.ofFn h).reverse) = A g h := by
  have hg : (List.ofFn g).length = r := by simp
  simp [vec, List.take_left' hg, List.drop_left' hg]

theorem exists_ofFn_append {L : Word N} (hL : L.length = 2 * r) :
    ∃ g h : Fin r → Fin N, L = List.ofFn g ++ (List.ofFn h).reverse := by
  obtain ⟨g, hg⟩ := exists_ofFn (I := L.take r) (r := r) (by simp; omega)
  obtain ⟨h, hh⟩ := exists_ofFn (I := (L.drop r).reverse) (r := r) (by simp; omega)
  exact ⟨g, h, by simp [hg, hh]⟩

theorem vec_reverse (A : LetterMatrix N r) {L : Word N} (hL : L.length = 2 * r) :
    vec A L.reverse = vec Aᵀ L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  rw [vec_ofFn, List.reverse_append, List.reverse_reverse, vec_ofFn, transpose_apply]

theorem closure_vec (A : LetterMatrix N r) : closure (2 * r) (vec A) = trace A := by
  simp [closure_two_mul, sum_words_eq_sum_ofFn, vec_ofFn, trace]

theorem trace_mul_eq_pair {A M : LetterMatrix N r} {Z : Word N → ℂ}
    (hZ : ∀ g h, Z (List.ofFn g ++ (List.ofFn h).reverse) = M h g) :
    trace (A * M) = pair (2 * r) (vec A) Z := by
  rw [pair, two_mul, sum_words_add, sum_words_eq_sum_ofFn, trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← sum_words_reverse, sum_words_eq_sum_ofFn, Matrix.diag_apply, Matrix.mul_apply]
  simp [vec_ofFn, hZ]

theorem lower_append_right {i : ℕ} (v : Word N → ℂ) {I : Word N} (hi : i < 2 * I.length + 1)
    (K : Word N) : lower i v (I ++ K) = lower i (fun J => v (J ++ K)) I := by
  induction I generalizing i v with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [lower]
  | cons a I ih =>
    obtain _ | _ | i := i
    · simp [lower]
    · simp [lower]
    · have shift : ∀ (u : Word N → ℂ) J, lower (i + 2) u (a :: J) =
          lower i (fun L => u (a :: L)) J := fun u J => by
        simp only [lower, Nat.add_mod_right, Nat.add_div_right i two_pos]
        split_ifs <;> rfl
      rw [List.cons_append, shift, shift]
      exact ih _ (by simp at hi; omega)

theorem lower_reverse {i m : ℕ} (hi : i < 2 * m - 1) (v : Word N → ℂ) {I : Word N}
    (hI : I.length + 1 = m) :
    lower (2 * m - 2 - i) v I = lower i (fun J => v J.reverse) I.reverse := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · obtain ⟨P, Q, rfl, hQ⟩ : ∃ P Q : Word N, I = P ++ Q ∧ Q.length = x :=
      ⟨I.take (I.length - x), I.drop (I.length - x), by simp, by simp; omega⟩
    have hx : 2 * m - 2 - 2 * x = 2 * P.length := by simp at hI; omega
    rw [hx, lower_even, lower_even, cap_append, List.reverse_append, ← hQ, ← List.length_reverse,
      cap_append]
    simp
  · obtain ⟨P, a, Q, rfl, hQ⟩ : ∃ (P : Word N) (a : Fin N) (Q : Word N), I = P ++ a :: Q ∧
        Q.length = x := ⟨I.take (I.length - x - 1), I[I.length - x - 1], I.drop (I.length - x), by
          conv_lhs => rw [← List.take_append_drop (I.length - x - 1) I,
            List.drop_eq_getElem_cons (by omega)]
          rw [show I.length - x - 1 + 1 = I.length - x by omega], by simp; omega⟩
    have hx : 2 * m - 2 - (2 * x + 1) = 2 * P.length + 1 := by simp at hI; omega
    rw [hx, lower_odd, lower_odd, merge_append, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, ← hQ, ← List.length_reverse, merge_append]
    simp

theorem lower_vec {A : LetterMatrix N r} {i : ℕ} (hi : i < 2 * r - 1)
    (hA : generator N r i * A = 0) {L : Word N} (hL : L.length + 1 = 2 * r) :
    lower i (vec A) L = 0 := by
  obtain ⟨I, K, rfl, hI⟩ : ∃ I K : Word N, L = I ++ K ∧ I.length + 1 = r :=
    ⟨L.take (r - 1), L.drop (r - 1), by simp, by simp; omega⟩
  obtain ⟨h, hh⟩ := exists_ofFn (I := K.reverse) (r := r) (by simp at hL ⊢; omega)
  obtain rfl : K = (List.ofFn h).reverse := by simp [hh]
  rw [lower_append_right _ (by omega)]
  refine (lower_eq_zero_iff hi _).2 ?_ I hI
  simp only [vec_ofFn]
  exact funext fun g => congrFun (congrFun hA g) h

theorem lower_vec' {A : LetterMatrix N r} {i : ℕ} (hi : i < 2 * r - 1)
    (hA : A * generator N r i = 0) {L : Word N} (hL : L.length + 1 = 2 * r) :
    lower (2 * (2 * r) - 2 - i) (vec A) L = 0 := by
  rw [lower_reverse (by omega) _ hL]
  have hA' : generator N r i * Aᵀ = 0 := by
    simpa [transpose_generator] using congrArg transpose hA
  rw [← lower_vec hi hA' (L := L.reverse) (by simpa using hL)]
  exact lower_congr (m := 2 * r - 1) (by omega) (fun J hJ => vec_reverse A (by omega))
    (by simp; omega)

theorem isCut_vec {A : LetterMatrix N r} (hleft : ∀ i < 2 * r - 1, generator N r i * A = 0)
    (hright : ∀ i < 2 * r - 1, A * generator N r i = 0) : IsCut (2 * r) (vec A) := by
  intro i hi hne L hL
  rcases Nat.lt_or_ge i (2 * r - 1) with h | h
  · exact lower_vec h (hleft i h) hL
  · have := lower_vec' (i := 2 * (2 * r) - 2 - i) (by omega) (hright _ (by omega)) hL
    rwa [show 2 * (2 * r) - 2 - (2 * (2 * r) - 2 - i) = i by omega] at this

theorem isCut_merge_vec {A : LetterMatrix N (r + 1)}
    (hleft : ∀ i < 2 * r, generator N (r + 1) i * A = 0)
    (hright : ∀ i < 2 * r, A * generator N (r + 1) i = 0) :
    IsCut (2 * r + 1) (lower (2 * r + 1) (vec A)) := by
  refine isCut_lower fun i hi h L hL => ?_
  rcases h with h | h
  · exact lower_vec (by omega) (hleft i (by omega)) (by omega)
  · have := lower_vec' (i := 2 * (2 * (r + 1)) - 2 - i) (by omega) (hright _ (by omega)) (L := L)
      (by omega)
    rwa [show 2 * (2 * (r + 1)) - 2 - (2 * (2 * (r + 1)) - 2 - i) = i by omega] at this

open scoped ComplexOrder in
theorem eq_smul_of_trace {f G : LetterMatrix N r} {β : ℂ} (hf : star f = f) (hG : star G = G)
    (hff : f * f = f) (hfG : f * G = G) (ht : trace f ≠ 0)
    (hfM : trace (f * G) = β * trace f) (hGM : trace (G * G) = β * trace G) :
    G = (trace G / trace f) • f := by
  have hβ : β = trace G / trace f := by rw [eq_div_iff ht, ← hfM, hfG]
  rw [← hβ, ← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  have hGf : trace (G * f) = trace G := by rw [trace_mul_comm, hfG]
  have hT : trace G = β * trace f := by rw [← hfM, hfG]
  rw [← star_eq_conjTranspose, star_sub, star_smul, hf, hG, sub_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, trace_sub, trace_smul, hfG, hff, hGf, hGM, smul_eq_mul]
  rw [hT]
  ring

def kernelMatrix (r : ℕ) (T : Kernel N) : LetterMatrix N r :=
  of fun g h => T (List.ofFn g) (List.ofFn h)

def intervalGram (s : ℕ) (w : Word N → ℂ) : Kernel N := fun I K =>
  ∑ J ∈ words N s, w (I ++ J) * star (w (K ++ J))

def gramVector (r s : ℕ) (w : Word N → ℂ) : Word N → ℂ :=
  turnback r s (MagicUnitary.tensor (r + s) w (MagicUnitary.conjReverse w))

theorem gramVector_append {s : ℕ} (w : Word N → ℂ) {I : Word N} (hI : I.length = r) (K : Word N) : gramVector r s w (I ++ K.reverse) = intervalGram s w I K := by
  have := turnback_append s (MagicUnitary.tensor (r + s) w (MagicUnitary.conjReverse w)) I K.reverse
  rw [hI] at this
  rw [gramVector, this]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hlen : (I ++ J).length = r + s := by simp [hI, mem_words.1 hJ]
  rw [MagicUnitary.tensor, List.take_left' hlen, List.drop_left' hlen]
  simp [MagicUnitary.conjReverse]

theorem IsHighest.sum_eq_zero {k : ℕ} {w : Word N → ℂ} (hw : IsHighest k w) {I J : Word N}
    (h : I.length + J.length + 1 = k) : ∑ a, w (I ++ a :: J) = 0 := by
  rw [← cap_append]
  exact hw.capFree _ (by omega) _ (by simp; omega)

theorem IsHighest.eq_zero_of_repeat {k : ℕ} {w : Word N → ℂ} (hw : IsHighest k w) {I J : Word N}
    {a : Fin N} (h : I.length + J.length + 2 = k) : w (I ++ a :: a :: J) = 0 := by
  rw [← merge_append w]
  exact hw.mergeFree _ (by omega) _ (by simp; omega)

theorem isHighest_of_pointwise {v : Word N → ℂ}
    (hcap : ∀ I J : Word N, I.length + J.length + 1 = r → ∑ a, v (I ++ a :: J) = 0)
    (hmerge : ∀ (I J : Word N) a, I.length + J.length + 2 = r → v (I ++ a :: a :: J) = 0) :
    IsHighest r v where
  capFree x hx I hI := by
    have := cap_append v (I.take x) (I.drop x)
    rw [List.take_append_drop, List.length_take, min_eq_left (by omega)] at this
    exact this.trans (hcap _ _ (by simp; omega))
  mergeFree x hx I hI := by
    have hsplit : I = I.take x ++ I[x] :: I.drop (x + 1) := by simp
    have := merge_append v (I.take x) (I.drop (x + 1)) I[x]
    rw [← hsplit, List.length_take, min_eq_left (by omega)] at this
    exact this.trans (hmerge _ _ _ (by simp; omega))

theorem IsHighest.intervalGram_left {s : ℕ} {w : Word N → ℂ} (hw : IsHighest (r + s) w)
    (K : Word N) : IsHighest r fun I => intervalGram s w I K := by
  refine isHighest_of_pointwise (fun I J h => ?_) fun I J a h => ?_
  · simp only [intervalGram]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun L hL => ?_
    rw [← Finset.sum_mul]
    simp only [List.append_assoc, List.cons_append]
    rw [hw.sum_eq_zero (by simp [mem_words.1 hL]; omega), zero_mul]
  · refine Finset.sum_eq_zero fun L hL => ?_
    simp only [List.append_assoc, List.cons_append]
    rw [hw.eq_zero_of_repeat (by simp [mem_words.1 hL]; omega), zero_mul]

theorem star_intervalGram (s : ℕ) (w : Word N → ℂ) (I K : Word N) :
    star (intervalGram s w I K) = intervalGram s w K I := by
  simp [intervalGram, mul_comm]

theorem IsHighest.star {v : Word N → ℂ} (hv : IsHighest r v) : IsHighest r fun I => star (v I) :=
  isHighest_of_pointwise (fun I J h => by rw [← star_sum, hv.sum_eq_zero h, star_zero])
    fun I J a h => by rw [hv.eq_zero_of_repeat h, star_zero]

theorem trace_intervalGram (s : ℕ) (w : Word N → ℂ) : trace (kernelMatrix r (intervalGram s w)) =
    (∑ I ∈ words N (r + s), ‖w I‖ ^ 2 : ℝ) := by
  rw [sum_words_add, trace, sum_words_eq_sum_ofFn]
  push_cast
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun J _ => ?_
  exact Complex.mul_conj' _

theorem star_kernelMatrix_intervalGram (s : ℕ) (w : Word N → ℂ) :
    star (kernelMatrix r (intervalGram s w)) = kernelMatrix r (intervalGram s w) := by
  ext g h
  exact star_intervalGram s w _ _

theorem generator_mul_intervalGram {s i : ℕ} {w : Word N → ℂ} (hw : IsHighest (r + s) w)
    (hi : i < 2 * r - 1) : generator N r i * kernelMatrix r (intervalGram s w) = 0 := by
  ext g h
  exact congrFun ((lower_eq_zero_iff hi _).1
    ((isHighest_iff_lower _).1 (hw.intervalGram_left (List.ofFn h)) i hi)) g

theorem mul_generator_eq_zero {A : LetterMatrix N r} (hA : star A = A) {i : ℕ}
    (h : generator N r i * A = 0) : A * generator N r i = 0 := by
  simpa [star_mul, hA, star_generator] using congrArg star h

theorem trace_mul_intervalGram (s : ℕ) (w : Word N → ℂ) (A : LetterMatrix N r) :
    trace (A * kernelMatrix r (intervalGram s w)) =
      pair (2 * r) (vec A) fun L => star (gramVector r s w L) :=
  trace_mul_eq_pair fun g h => by
    rw [gramVector_append w (by simp), star_intervalGram]
    rfl

theorem MagicUnitary.IsFixed.gramVector {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A}
    {s : ℕ} {w : Word N → ℂ} (h : M.IsFixed (r + s) w) :
    M.IsFixed (2 * r) (General.gramVector r s w) := by
  rw [two_mul]
  refine MagicUnitary.IsFixed.turnback ?_
  have := h.tensor h.conjReverse
  rwa [show r + s + (r + s) = r + 2 * s + r by ring] at this

theorem MagicUnitary.IsFirstDifference.intervalGram_eq {A : Type*} [CStarAlgebra A]
    {M : MagicUnitary N A} (hN : 4 ≤ N) {s : ℕ} {z w : Word N → ℂ}
    (h : M.IsFirstDifference (r + s) z) (hfix : M.IsFixed (r + s) w) (hw : IsHighest (r + s) w)
    (hrs : r < s) : kernelMatrix r (intervalGram s w) =
      (((∑ I ∈ words N (r + s), ‖w I‖ ^ 2) / dimension (N : ℝ) r : ℝ) : ℂ) •
        partialProjection N r (2 * r - 1) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hfree := (isNoncrossing_iff.2 (h.lower _ (by omega) _ hfix.gramVector)).conj
  obtain ⟨β, hβ⟩ := hfree.exists_pair_eq_closure
  have key : ∀ X : LetterMatrix N r, star X = X → (∀ i < 2 * r - 1, generator N r i * X = 0) →
      trace (X * kernelMatrix r (intervalGram s w)) = β * trace X := fun X hX hkill => by
    rw [trace_mul_intervalGram, hβ _ (isCut_vec hkill fun i hi => mul_generator_eq_zero hX
      (hkill i hi)), closure_vec]
  have hkill := fun i (hi : i < 2 * r - 1) => generator_mul_intervalGram hw hi
  have hstar := star_partialProjection (N := N) (r := r) (2 * r - 1)
  rw [Complex.ofReal_div, ← trace_intervalGram, ← trace_projection hN]
  exact eq_smul_of_trace hstar (star_kernelMatrix_intervalGram s w)
    (partialProjection_mul_self hN le_rfl) (partialProjection_mul hkill)
    (by rw [trace_projection hN]; exact_mod_cast (dimension_pos hN' r).ne')
    (key _ hstar fun i hi => generator_mul_partialProjection hN le_rfl hi)
    (key _ (star_kernelMatrix_intervalGram s w) hkill)

def letterPart (x : Fin r) (A : LetterMatrix N r) : LetterMatrix N r :=
  ∑ a, letterIs x a * A * letterIs x a

theorem letterIs_mul_self (x : Fin r) (a : Fin N) :
    (letterIs x a * letterIs x a : LetterMatrix N r) = letterIs x a := by simp [letterIs]

theorem letterIs_mul_of_ne (x : Fin r) {a b : Fin N} (h : a ≠ b) :
    (letterIs x a * letterIs x b : LetterMatrix N r) = 0 := by
  rw [letterIs, letterIs, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext I
  by_cases ha : I x = a <;> simp [ha, h]

theorem commute_letterPart (x : Fin r) (A : LetterMatrix N r) (a : Fin N) :
    Commute (letterPart x A) (letterIs x a) := by
  have left : letterIs x a * letterPart x A = letterIs x a * A * letterIs x a := by
    rw [letterPart, Finset.mul_sum, Finset.sum_eq_single a]
    · rw [← mul_assoc, ← mul_assoc, letterIs_mul_self]
    · intro b _ hb
      rw [← mul_assoc, ← mul_assoc, letterIs_mul_of_ne _ hb.symm, zero_mul, zero_mul]
    · simp
  have right : letterPart x A * letterIs x a = letterIs x a * A * letterIs x a := by
    rw [letterPart, Finset.sum_mul, Finset.sum_eq_single a]
    · rw [mul_assoc, letterIs_mul_self]
    · intro b _ hb
      rw [mul_assoc, letterIs_mul_of_ne _ hb, mul_zero]
    · simp
  exact right.trans left.symm

theorem commute_letterPart_of_commute (x : Fin r) {y : Fin r} {A : LetterMatrix N r} {a : Fin N}
    (hA : Commute A (letterIs y a)) : Commute (letterPart x A) (letterIs y a) := by
  have hletter : ∀ b, Commute (letterIs x b : LetterMatrix N r) (letterIs y a) := fun b =>
    commute_diagonal _ _
  exact Commute.sum_left _ _ _ fun b _ => ((hletter b).mul_left hA).mul_left (hletter b)

theorem trace_mul_letterPart {x : Fin r} {X : LetterMatrix N r} (A : LetterMatrix N r)
    (hX : ∀ a, Commute X (letterIs x a)) : trace (X * letterPart x A) = trace (X * A) := by
  calc trace (X * letterPart x A)
      = ∑ a, trace (letterIs x a * (X * A)) := by
        rw [letterPart, Finset.mul_sum, trace_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← (hX a).eq,
          mul_assoc X, letterIs_mul_self]
    _ = trace (X * A) := by rw [← trace_sum, ← Finset.sum_mul, sum_letterIs, one_mul]

theorem star_letterPart (x : Fin r) {A : LetterMatrix N r} (hA : star A = A) :
    star (letterPart x A) = letterPart x A := by
  have hletter : ∀ a : Fin N, star (letterIs x a) = letterIs x a := fun a => by
    rw [letterIs, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext I
    by_cases h : I x = a <;> simp [h]
  simp [letterPart, star_sum, hA, hletter, mul_assoc]

theorem generator_mul_letterPart {x : Fin r} {A : LetterMatrix N r} {i : ℕ} (hi : i < 2 * r - 1)
    (hx : i ≠ 2 * x) (hA : generator N r i * A = 0) : generator N r i * letterPart x A = 0 := by
  rw [letterPart, Finset.mul_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← mul_assoc, ← mul_assoc, (commute_generator_letterIs hi hx a).eq, mul_assoc _ _ A, hA,
    mul_zero, zero_mul]

theorem vec_eq_dup {X : LetterMatrix N (r + 1)} (hX : ∀ a, Commute X (letterIs (Fin.last r) a))
    {L : Word N} (hL : L.length = 2 * (r + 1)) : vec X L = dup r (merge r (vec X)) L := by
  obtain ⟨g, h, rfl⟩ := exists_ofFn_append hL
  set P := List.ofFn fun i => g (Fin.castSucc i) with hP
  set Q := (List.ofFn fun i => h (Fin.castSucc i)).reverse
  have hsplit : List.ofFn g ++ (List.ofFn h).reverse =
      P ++ g (Fin.last r) :: h (Fin.last r) :: Q := by
    rw [List.ofFn_succ' g, List.ofFn_succ' h]
    simp [P, Q]
  have hlen : P.length = r := by simp [hP]
  have hdup := dup_append (merge r (vec X)) P Q (g (Fin.last r)) (h (Fin.last r))
  have hmerge := merge_append (vec X) P Q (g (Fin.last r))
  rw [hlen] at hdup hmerge
  rw [hsplit, hdup, hmerge]
  split_ifs with hgh
  · rw [← hgh]
  · rw [← hsplit, vec_ofFn]
    have := congrFun (congrFun (hX (h (Fin.last r))).eq g) h
    simpa [letterIs, hgh] using this

theorem pair_vec_eq_pair_merge {X : LetterMatrix N (r + 1)}
    (hX : ∀ a, Commute X (letterIs (Fin.last r) a)) (Z : Word N → ℂ) :
    pair (2 * (r + 1)) (vec X) Z = pair (2 * r + 1) (merge r (vec X)) (merge r Z) := by
  rw [pair_comm, pair_congr (fun _ _ => rfl) fun L hL => vec_eq_dup hX hL, pair_comm (2 * r + 1)]
  exact pair_dup (b := 2 * r + 1) (x := r) (by omega) _ _

theorem MagicUnitary.IsFirstDifference.letterPart_intervalGram_eq {A : Type*} [CStarAlgebra A]
    {M : MagicUnitary N A} (hN : 4 ≤ N) {s : ℕ} {z w : Word N → ℂ}
    (h : M.IsFirstDifference (r + 1 + s) z) (hfix : M.IsFixed (r + 1 + s) w)
    (hw : IsHighest (r + 1 + s) w) (hrs : r < s) :
    letterPart (Fin.last r) (kernelMatrix (r + 1) (intervalGram s w)) =
      (((∑ I ∈ words N (r + 1 + s), ‖w I‖ ^ 2) / (N * endedDimension (N : ℝ) r) : ℝ) : ℂ) •
        partialProjection N (r + 1) (2 * r) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hfixed : M.IsFixed (2 * r + 1) (merge r (gramVector (r + 1) s w)) :=
    MagicUnitary.IsFixed.merge (by omega) hfix.gramVector
  have hfree : IsNoncrossing (2 * r + 1) (merge r fun L => star (gramVector (r + 1) s w L)) := by
    refine (isNoncrossing_iff.2 (h.lower _ (by omega) _ hfixed)).conj.congr fun L hL => ?_
    obtain ⟨P, a, Q, rfl, rfl⟩ : ∃ (P : Word N) (a : Fin N) (Q : Word N), L = P ++ a :: Q ∧
        P.length = r := ⟨L.take r, L[r], L.drop (r + 1), by simp, by simp; omega⟩
    rw [merge_append, merge_append]
  obtain ⟨β, hβ⟩ := hfree.exists_pair_eq_closure
  set G := kernelMatrix (r + 1) (intervalGram s w)
  have key : ∀ X : LetterMatrix N (r + 1), star X = X →
      (∀ i < 2 * r, generator N (r + 1) i * X = 0) →
      (∀ a, Commute X (letterIs (Fin.last r) a)) → trace (X * letterPart (Fin.last r) G) = β * trace X :=
    fun X hX hkill hcomm => by
      have hcut := isCut_merge_vec hkill fun i hi => mul_generator_eq_zero hX (hkill i hi)
      rw [trace_mul_letterPart G hcomm, trace_mul_intervalGram, pair_vec_eq_pair_merge hcomm,
        ← lower_odd, hβ _ hcut, ← closure_vec X]
      rfl
  have hkill : ∀ i < 2 * r, generator N (r + 1) i * letterPart (Fin.last r) G = 0 := fun i hi =>
    generator_mul_letterPart (by omega) (by simp; omega)
      (generator_mul_intervalGram hw (by omega))
  have hstar := star_partialProjection (N := N) (r := r + 1) (2 * r)
  have hstarG : star (letterPart (Fin.last r) G) = letterPart (Fin.last r) G :=
    star_letterPart _ (star_kernelMatrix_intervalGram s w)
  have htrace : trace (letterPart (Fin.last r) G) = trace G := by
    simpa using trace_mul_letterPart (x := Fin.last r) (X := 1) G fun a => Commute.one_left _
  rw [Complex.ofReal_div, ← trace_intervalGram, ← trace_endedProjection hN, ← htrace]
  refine eq_smul_of_trace hstar hstarG (partialProjection_mul_self hN (by omega))
    (partialProjection_mul hkill) ?_
    (key _ hstar (fun i hi => generator_mul_partialProjection hN (by omega) hi)
      (commute_partialProjection_letterIs _ (by omega) le_rfl))
    (key _ hstarG hkill (commute_letterPart _ G))
  rw [trace_endedProjection hN]
  have := endedDimension_pos hN' r
  exact_mod_cast (by positivity : (N : ℝ) * endedDimension (N : ℝ) r ≠ 0)

def IsDoubleCut (m : ℕ) (X : Word N → ℂ) : Prop :=
  ∀ i < 2 * m - 1, i ≠ 0 → i ≠ m → ∀ I, I.length + 1 = m → lower i X I = 0

theorem IsDoubleCut.lower_zero {k : ℕ} {X : Word N → ℂ} (hX : IsDoubleCut (k + 1) X) :
    IsCut k (lower 0 X) := by
  intro i hi hik I hI
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [← lower_lower (Nat.zero_le i)]
  exact lower_eq_zero (m := k) (by omega)
    (fun J hJ => hX (i + 2) (by omega) (by omega) (by omega) J (by omega)) (by omega)

theorem IsDoubleCut.lower_succ {k : ℕ} {X : Word N → ℂ} (hX : IsDoubleCut (k + 2) X) :
    IsDoubleCut (k + 1) (lower (k + 2) X) := by
  intro i hi h0 hik I hI
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · rw [lower_lower (by omega)]
    exact lower_eq_zero (m := k) (by omega)
      (fun J hJ => hX i (by omega) h0 (by omega) J (by omega)) (by omega)
  · rw [← lower_lower (by omega)]
    exact lower_eq_zero (m := k) (by omega)
      (fun J hJ => hX (i + 2) (by omega) (by omega) (by omega) J (by omega)) (by omega)

theorem IsNoncrossing.exists_pair_eq_closure_lower {m : ℕ} {Z : Word N → ℂ}
    (h : IsNoncrossing m Z) : m ≠ 0 →
      ∃ β : ℂ, ∀ X, IsDoubleCut m X → pair m X Z = β * closure (m - 1) (lower 0 X) := by
  have step : ∀ {k i : ℕ} {Z : Word N → ℂ}, i < 2 * k + 1 → IsNoncrossing k Z →
      (k ≠ 0 → ∃ β : ℂ, ∀ X, IsDoubleCut k X → pair k X Z = β * closure (k - 1) (lower 0 X)) →
      ∃ β : ℂ, ∀ X, IsDoubleCut (k + 1) X → pair k (lower i X) Z = β * closure k (lower 0 X) := by
    intro k i Z hi hZ ih
    rcases eq_or_ne i 0 with rfl | h0
    · obtain ⟨β, hβ⟩ := hZ.exists_pair_eq_closure
      exact ⟨β, fun X hX => hβ _ hX.lower_zero⟩
    rcases eq_or_ne i (k + 1) with rfl | hik
    · obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      obtain ⟨β, hβ⟩ := ih (by omega)
      refine ⟨β, fun X hX => ?_⟩
      rw [hβ _ hX.lower_succ, Nat.add_sub_cancel, closure,
        funext (lower_lower (Nat.zero_le k) X)]
    · refine ⟨0, fun X hX => ?_⟩
      rw [zero_mul, ← pair_zero_left k Z]
      exact pair_congr (fun I hI => hX i (by omega) h0 hik I (by omega)) fun _ _ => rfl
  induction h with
  | unit => exact fun h => absurd rfl h
  | zero => exact fun _ => ⟨0, fun X _ => by simp [pair]⟩
  | @single k x z hx hz ih =>
    intro _
    simpa only [pair_single hx, lower_even, Nat.add_sub_cancel] using
      step (i := 2 * x) (by omega) hz ih
  | @dup k x z hx hz ih =>
    intro _
    simpa only [pair_dup hx, lower_odd, Nat.add_sub_cancel] using
      step (i := 2 * x + 1) (by omega) hz ih
  | add _ _ h h' =>
    intro hm
    obtain ⟨β, hβ⟩ := h hm
    obtain ⟨γ, hγ⟩ := h' hm
    refine ⟨β + γ, fun X hX => ?_⟩
    rw [add_mul, ← hβ X hX, ← hγ X hX]
    simp [pair, mul_add, Finset.sum_add_distrib]
  | smul c _ h =>
    intro hm
    obtain ⟨β, hβ⟩ := h hm
    refine ⟨c * β, fun X hX => ?_⟩
    rw [mul_assoc, ← hβ X hX]
    simp [pair, Finset.mul_sum, mul_left_comm]
  | congr _ hz h =>
    intro hm
    obtain ⟨β, hβ⟩ := h hm
    exact ⟨β, fun X hX => (pair_congr (fun _ _ => rfl) hz).trans (hβ X hX)⟩

def closeEnds (X : Word N → ℂ) : Word N → ℂ := merge 0 (MagicUnitary.rotate X)

theorem closeEnds_cons (X : Word N → ℂ) (a : Fin N) (I : Word N) :
    closeEnds X (a :: I) = X (a :: (I ++ [a])) := by
  simp [closeEnds, MagicUnitary.rotate]

theorem lower_closeEnds (X : Word N → ℂ) {i : ℕ} (hi : i ≠ 0) (a : Fin N) {I : Word N}
    (hiI : i < 2 * I.length + 3) : lower i (closeEnds X) (a :: I) = lower i X (a :: I ++ [a]) := by
  rw [lower_append_right _ (by simp; omega)]
  obtain _ | _ | i := i
  · exact absurd rfl hi
  · simp [lower, closeEnds_cons]
  · have shift : ∀ (u : Word N → ℂ) J, lower (i + 2) u (a :: J) =
        lower i (fun L => u (a :: L)) J := fun u J => by
      simp only [lower, Nat.add_mod_right, Nat.add_div_right i two_pos]
      split_ifs <;> rfl
    rw [shift, shift]
    simp [closeEnds_cons]

theorem isDoubleCut_closeEnds {A : LetterMatrix N (r + 2)} (hstar : star A = A)
    (hleft : ∀ i < 2 * r + 1, generator N (r + 2) (i + 1) * A = 0) :
    IsDoubleCut (2 * r + 2) (closeEnds (lower (2 * r + 3) (vec A))) := by
  intro i hi h0 him L hL
  obtain ⟨a, I, rfl⟩ : ∃ a I, L = a :: I := List.exists_cons_of_length_pos (by omega)
  simp only [List.length_cons] at hL
  rw [lower_closeEnds _ h0 _ (by omega)]
  have hlen : (a :: I ++ [a]).length = 2 * r + 2 := by simp; omega
  rcases Nat.lt_or_ge i (2 * r + 2) with h | h
  · rw [lower_lower (j := 2 * r + 1) (by omega)]
    refine lower_eq_zero (m := 2 * r + 2) (by omega) (fun J hJ => ?_) hlen
    obtain ⟨i, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    exact lower_vec (by omega) (hleft i (by omega)) (by omega)
  · rw [← lower_lower (by omega)]
    refine lower_eq_zero (m := 2 * r + 2) (by omega) (fun J hJ => ?_) hlen
    have hkill := hleft (4 * r + 3 - i) (by omega)
    have := lower_vec' (by omega) (mul_generator_eq_zero hstar hkill) (L := J) (by omega)
    rwa [show 2 * (2 * (r + 2)) - 2 - (4 * r + 3 - i + 1) = i + 2 by omega] at this

theorem merge_at (X : Word N → ℂ) {P : Word N} (hP : P.length = r) (a : Fin N) (Q : Word N) :
    merge r X (P ++ a :: Q) = X (P ++ a :: a :: Q) := by
  subst hP
  exact merge_append X P Q a

theorem closure_closeEnds (A : LetterMatrix N (r + 2)) :
    closure (2 * r + 1) (lower 0 (closeEnds (lower (2 * r + 3) (vec A)))) = trace A := by
  have term : ∀ J ∈ words N r, ∀ a b : Fin N,
      closeEnds (lower (2 * r + 3) (vec A)) (a :: (J ++ b :: J.reverse)) =
        vec A (a :: (J ++ [b]) ++ (a :: (J ++ [b])).reverse) := fun J hJ a b => by
    have := merge_at (r := r + 1) (vec A) (P := a :: J) (by simp [mem_words.1 hJ]) b
      (J.reverse ++ [a])
    rw [closeEnds_cons, show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd]
    simpa using this
  rw [← closure_vec A, closure_two_mul, closure, closure_two_mul, sum_words_succ, lower_even]
  simp only [MagicUnitary.sum_words_snoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hcap := cap_append (lower 0 (closeEnds (lower (2 * r + 3) (vec A)))) J J.reverse
  rw [mem_words.1 hJ] at hcap
  rw [hcap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show lower 0 (closeEnds (lower (2 * r + 3) (vec A))) =
    cap 0 (closeEnds (lower (2 * r + 3) (vec A))) from lower_even 0 _, cap_zero]
  exact Finset.sum_congr rfl fun a _ => term J hJ a b

theorem vec_eq_zero_of_ends {X : LetterMatrix N (r + 1)} (hX : ∀ a, Commute X (letterIs 0 a))
    {i j : Fin N} (hij : i ≠ j) {K : Word N} (hK : K.length = 2 * r) :
    vec X (i :: (K ++ [j])) = 0 := by
  obtain ⟨g, h, hgh⟩ := exists_ofFn_append (r := r + 1) (L := i :: (K ++ [j])) (by simp; omega)
  have hi : i = g 0 := by
    rw [List.ofFn_succ] at hgh
    exact (List.cons.inj hgh).1
  have hj : j = h 0 := by
    have := congrArg List.reverse hgh
    rw [List.reverse_append, List.reverse_reverse, List.ofFn_succ (f := h), List.reverse_cons,
      List.reverse_append] at this
    exact (List.cons.inj this).1
  rw [hgh, vec_ofFn]
  have := congrFun (congrFun (hX j).eq g) h
  simpa [letterIs, ← hi, ← hj, hij] using this

theorem lower_vec_eq_cyclicDup {X : LetterMatrix N (r + 2)} (hX : ∀ a, Commute X (letterIs 0 a))
    {L : Word N} (hL : L.length = 2 * r + 3) :
    lower (2 * r + 3) (vec X) L = cyclicDup (closeEnds (lower (2 * r + 3) (vec X))) L := by
  obtain ⟨i, I, j, rfl, hI⟩ := exists_ends hL
  rw [cyclicDup_ends, closeEnds_cons]
  split_ifs with hij
  · rw [hij]
  · obtain ⟨P, c, Q, rfl, hP⟩ : ∃ (P : Word N) (c : Fin N) (Q : Word N), I = P ++ c :: Q ∧
        P.length = r := ⟨I.take r, I[r], I.drop (r + 1), by simp, by simp; omega⟩
    have := merge_at (r := r + 1) (vec X) (P := i :: P) (by simp [hP]) c (Q ++ [j])
    have hzero := vec_eq_zero_of_ends hX (Ne.symm hij) (K := P ++ c :: c :: Q)
      (by simp at hI ⊢; omega)
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd]
    simp only [List.append_assoc, List.cons_append] at this hzero ⊢
    rw [this, hzero]

theorem pair_vec_eq_pair_closeEnds {X : LetterMatrix N (r + 2)}
    (hfirst : ∀ a, Commute X (letterIs 0 a))
    (hlast : ∀ a, Commute X (letterIs (Fin.last (r + 1)) a)) (Z : Word N → ℂ) :
    pair (2 * (r + 2)) (vec X) Z = pair (2 * r + 2)
      (closeEnds (lower (2 * r + 3) (vec X))) (closeEnds (lower (2 * r + 3) Z)) := by
  rw [pair_vec_eq_pair_merge hlast, ← lower_odd, ← lower_odd,
    show 2 * (r + 1) + 1 = 2 * r + 1 + 2 by ring,
    pair_congr (fun L hL => lower_vec_eq_cyclicDup hfirst hL) fun _ _ => rfl]
  exact pair_cyclicDup (k := 2 * r + 1) _ _

theorem MagicUnitary.IsFirstDifference.bothParts_intervalGram_eq {A : Type*} [CStarAlgebra A]
    {M : MagicUnitary N A} (hN : 4 ≤ N) {s : ℕ} {z w : Word N → ℂ}
    (h : M.IsFirstDifference (r + 2 + s) z) (hfix : M.IsFixed (r + 2 + s) w)
    (hw : IsHighest (r + 2 + s) w) (hrs : r < s) :
    letterPart 0 (letterPart (Fin.last (r + 1)) (kernelMatrix (r + 2) (intervalGram s w))) =
      (((∑ I ∈ words N (r + 2 + s), ‖w I‖ ^ 2) / (N * dimension (N : ℝ) (r + 1)) : ℝ) : ℂ) •
        innerProjection N r := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hfixed : M.IsFixed (2 * r + 2)
      (closeEnds (merge (r + 1) (gramVector (r + 2) s w))) :=
    MagicUnitary.IsFixed.merge (by omega) (MagicUnitary.IsFixed.rotate
      (MagicUnitary.IsFixed.merge (k := 2 * r + 3) (by omega) hfix.gramVector))
  have hfree : IsNoncrossing (2 * r + 2)
      (closeEnds (General.lower (2 * r + 3) fun L => star (gramVector (r + 2) s w L))) := by
    refine (isNoncrossing_iff.2 (h.lower _ (by omega) _ hfixed)).conj.congr fun L hL => ?_
    obtain ⟨a, I, rfl⟩ : ∃ a I, L = a :: I := List.exists_cons_of_length_pos (by omega)
    obtain ⟨P, c, Q, rfl, hP⟩ : ∃ (P : Word N) (c : Fin N) (Q : Word N), I = P ++ c :: Q ∧
        P.length = r := by
      simp only [List.length_cons] at hL
      exact ⟨I.take r, I[r], I.drop (r + 1), by simp, by simp; omega⟩
    have := fun Y : Word N → ℂ =>
      merge_at (r := r + 1) Y (P := a :: P) (by simp [hP]) c (Q ++ [a])
    simp only [List.cons_append] at this
    rw [closeEnds_cons, closeEnds_cons, show 2 * r + 3 = 2 * (r + 1) + 1 by ring, lower_odd]
    simp only [List.append_assoc, List.cons_append]
    rw [this, this]
  obtain ⟨β, hβ⟩ := hfree.exists_pair_eq_closure_lower (by omega)
  set G := kernelMatrix (r + 2) (intervalGram s w)
  set G' := letterPart 0 (letterPart (Fin.last (r + 1)) G) with hG'
  have key : ∀ X : LetterMatrix N (r + 2), star X = X →
      (∀ i < 2 * r + 1, generator N (r + 2) (i + 1) * X = 0) →
      (∀ a, Commute X (letterIs 0 a)) → (∀ a, Commute X (letterIs (Fin.last (r + 1)) a)) →
      trace (X * G') = β * trace X := fun X hX hkill hfirst hlast => by
    rw [hG', trace_mul_letterPart _ hfirst, trace_mul_letterPart _ hlast, trace_mul_intervalGram,
      pair_vec_eq_pair_closeEnds hfirst hlast, hβ _ (isDoubleCut_closeEnds hX hkill),
      ← closure_closeEnds X]
    rfl
  have hkill : ∀ i < 2 * r + 1, generator N (r + 2) (i + 1) * G' = 0 := fun i hi =>
    generator_mul_letterPart (by omega) (by simp) (generator_mul_letterPart (by omega)
      (by simp; omega) (generator_mul_intervalGram hw (by omega)))
  have hstarG : star G' = G' :=
    star_letterPart _ (star_letterPart _ (star_kernelMatrix_intervalGram s w))
  have htrace : trace G' = trace G := by
    have hone : ∀ (x : Fin (r + 2)) (a : Fin N), Commute 1 (letterIs x a) := fun _ _ =>
      Commute.one_left _
    simpa using (trace_mul_letterPart (X := 1) (letterPart (Fin.last (r + 1)) G) (hone 0)).trans
      (trace_mul_letterPart G (hone _))
  rw [Complex.ofReal_div, ← trace_intervalGram, ← trace_innerProjection hN, ← htrace]
  refine eq_smul_of_trace star_innerProjection hstarG (innerProjection_mul_self hN)
    (innerProjection_mul hkill) ?_
    (key _ star_innerProjection (fun i hi => generator_mul_innerProjection hN hi)
      (commute_innerProjection_letterIs (.inl rfl)) (commute_innerProjection_letterIs (.inr rfl)))
    (key _ hstarG hkill (commute_letterPart _ _)
      fun a => commute_letterPart_of_commute _ (commute_letterPart _ G a))
  rw [trace_innerProjection hN]
  have := dimension_pos hN' (r + 1)
  exact_mod_cast (by positivity : (N : ℝ) * dimension (N : ℝ) (r + 1) ≠ 0)

end MaxQSub.General
