import MaxQSub.General.Closure
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals

namespace MaxQSub.General

variable {N : ℕ}

abbrev Pattern := List ℕ

def label (hN : 6 ≤ N) (i : ℕ) : Fin N := ⟨i % N, Nat.mod_lt _ (by omega)⟩

theorem label_inj (hN : 6 ≤ N) {i j : ℕ} (hi : i < 6) (hj : j < 6) :
    label hN i = label hN j ↔ i = j := by
  simp [label, Nat.mod_eq_of_lt (show i < N by omega), Nat.mod_eq_of_lt (show j < N by omega)]

theorem sum_eq_sum_label_add_fresh (hN : 6 ≤ N) (f : Fin N → ℂ) {D : Finset ℕ}
    (hD : ∀ i ∈ D, i < 6) (c : ℂ) (hf : ∀ a, (∀ i ∈ D, a ≠ label hN i) → f a = c) :
    ∑ a, f a = ∑ i ∈ D, f (label hN i) + (N - D.card) * c := by
  classical
  have hinj : Set.InjOn (label hN) D := fun i hi j hj h => (label_inj hN (hD i hi) (hD j hj)).1 h
  have hcard : (D.image (label hN)).card = D.card := Finset.card_image_of_injOn hinj
  have hle : D.card ≤ N := by
    rw [← hcard]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  rw [← Finset.sum_add_sum_compl (D.image (label hN)), Finset.sum_image hinj,
    Finset.sum_congr rfl fun a ha => hf a fun i hi h =>
      Finset.mem_compl.1 ha (Finset.mem_image.2 ⟨i, hi, h.symm⟩),
    Finset.sum_const, Finset.card_compl, hcard, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hle]

theorem map_swap_label (hN : 6 ≤ N) {P : Pattern} {b : Fin N} {c : ℕ} (hc : c < 6)
    (hP : ∀ i ∈ P, i < 6) (hcP : c ∉ P) (hb : ∀ i ∈ P, b ≠ label hN i) :
    (P.map (label hN)).map (Equiv.swap (label hN c) b) = P.map (label hN) := by
  rw [List.map_map]
  refine List.map_congr_left fun i hi => Equiv.swap_apply_of_ne_of_ne ?_ (hb i hi).symm
  exact fun h => hcP ((label_inj hN (hP i hi) hc).1 h ▸ hi)

def pivotFrom (P : Pattern) : Pattern → Option (Pattern × ℕ × Pattern)
  | [] => none
  | a :: Q => if a ∉ P ∧ a ∉ Q then some (P, a, Q) else pivotFrom (P ++ [a]) Q

def pivot : Pattern → Option (Pattern × ℕ × Pattern) := pivotFrom []

theorem pivotFrom_eq_some {P Q P' Q' : Pattern} {a : ℕ}
    (h : pivotFrom P Q = some (P', a, Q')) : P ++ Q = P' ++ a :: Q' ∧ a ∉ P' ∧ a ∉ Q' := by
  induction Q generalizing P with
  | nil => simp [pivotFrom] at h
  | cons b Q ih =>
    rw [pivotFrom] at h
    split_ifs at h with hb
    · obtain ⟨rfl, rfl, rfl⟩ : P = P' ∧ b = a ∧ Q = Q' := by simpa using h
      exact ⟨rfl, hb⟩
    · simpa using ih h

theorem pivotFrom_eq_none {P Q P' Q' : Pattern} {a : ℕ} (h : pivotFrom P Q = none)
    (hQ : Q = P' ++ a :: Q') : a ∈ P ++ P' ∨ a ∈ Q' := by
  induction Q generalizing P P' with
  | nil => simp at hQ
  | cons b Q ih =>
    rw [pivotFrom] at h
    split_ifs at h with hb
    cases P' with
    | nil =>
      obtain ⟨rfl, rfl⟩ : b = a ∧ Q = Q' := by simpa using hQ
      simp only [List.append_nil]
      tauto
    | cons c P' =>
      obtain ⟨rfl, rfl⟩ : b = c ∧ Q = P' ++ a :: Q' := by simpa using hQ
      simpa using ih h rfl

def cyclicallyReduced (p : Pattern) : Prop :=
  List.IsChain (· ≠ ·) p ∧ p.head? ≠ p.getLast?

instance : DecidablePred cyclicallyReduced := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem cap_append {E : Type*} [AddCommGroup E] (v : Word N → E) (I J : Word N) :
    cap I.length v (I ++ J) = ∑ a, v (I ++ a :: J) := by
  induction I generalizing v with
  | nil => simp
  | cons i I ih => simpa using ih fun L => v (i :: L)

theorem merge_append {E : Type*} [AddCommGroup E] (v : Word N → E) (I J : Word N) (a : Fin N) :
    merge I.length v (I ++ a :: J) = v (I ++ a :: a :: J) := by
  induction I generalizing v with
  | nil => simp
  | cons i I ih => simpa using ih fun L => v (i :: L)

theorem IsCyclicallyHighest.cap_at {k : ℕ} {w : Word N → ℂ} (hw : IsCyclicallyHighest k w)
    {I J : Word N} (h : I.length + J.length + 1 = k) : ∑ a, w (I ++ a :: J) = 0 := by
  rw [← cap_append w I]
  exact hw.capFree _ (by omega) _ (by simp; omega)

theorem IsCyclicallyHighest.merge_at {k : ℕ} {w : Word N → ℂ} (hw : IsCyclicallyHighest k w)
    {I J : Word N} {a : Fin N} (h : I.length + J.length + 2 = k) : w (I ++ a :: a :: J) = 0 := by
  rw [← merge_append w I]
  exact hw.mergeFree _ (by omega) _ (by simp; omega)

theorem IsCyclicallyHighest.ends_eq {k : ℕ} {w : Word N → ℂ} (hw : IsCyclicallyHighest k w)
    {I : Word N} {a : Fin N} (h : I.length + 2 = k) : w (a :: (I ++ [a])) = 0 := by
  simpa [MagicUnitary.rotate] using hw.cyclic (a :: I) (by simpa using h)

theorem not_isChain_ne {α : Type*} [DecidableEq α] {l : List α} (h : ¬ List.IsChain (· ≠ ·) l) :
    ∃ I a J, l = I ++ a :: a :: J := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      by_cases hab : a = b
      · exact ⟨[], a, l, by simp [hab]⟩
      · obtain ⟨I, c, J, hl⟩ := ih fun h' => h (by simpa [hab] using h')
        exact ⟨a :: I, c, J, by rw [hl]; rfl⟩

theorem IsCyclicallyHighest.eq_zero_of_not_reduced {k : ℕ} {w : Word N → ℂ}
    (hw : IsCyclicallyHighest k w) (hN : 6 ≤ N) {p : Pattern} (hp : p.length = k) (hk : 2 ≤ k)
    (h : ¬ cyclicallyReduced p) : w (p.map (label hN)) = 0 := by
  rw [cyclicallyReduced, not_and_or, not_not] at h
  rcases h with h | h
  · obtain ⟨I, a, J, rfl⟩ := not_isChain_ne h
    simp only [List.map_append, List.map_cons]
    exact hw.merge_at (by simp at hp ⊢; omega)
  · obtain ⟨a, q, rfl⟩ : ∃ a q, p = a :: q := List.exists_cons_of_length_pos (by omega)
    obtain ⟨I, b, rfl⟩ := (List.eq_nil_or_concat' q).resolve_left (by rintro rfl; simp at hp; omega)
    obtain rfl : a = b := by simpa [List.getLast?_cons] using h
    simpa using hw.ends_eq (I := I.map (label hN)) (a := label hN a) (by simp at hp ⊢; omega)

theorem fresh_mul {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N)
    {P Q : Pattern} {a : ℕ} (hk : (P ++ a :: Q).length = k) (hlt : ∀ i ∈ P ++ a :: Q, i < 6)
    (haP : a ∉ P) (haQ : a ∉ Q)
    (hcap : ∑ c, v (P.map (label hN) ++ c :: Q.map (label hN)) = 0) :
    (N - (P ++ Q).toFinset.card) * v ((P ++ a :: Q).map (label hN)) =
      - ∑ b ∈ (P ++ Q).toFinset, v ((P ++ b :: Q).map (label hN)) := by
  rw [sum_eq_sum_label_add_fresh hN _ (D := (P ++ Q).toFinset) (fun i hi => hlt i (by
    simp at hi ⊢; tauto)) (v ((P ++ a :: Q).map (label hN)))] at hcap
  · simp only [List.map_append, List.map_cons] at hcap ⊢
    linear_combination hcap
  · intro b hb
    rw [← hv (Equiv.swap (label hN a) b) _ (by simpa using hk)]
    simp only [List.map_append, List.map_cons, Equiv.swap_apply_right]
    rw [map_swap_label hN (hlt a (by simp)) (fun i hi => hlt i (by simp [hi])) haP
        (fun i hi => hb i (by simp [hi])),
      map_swap_label hN (hlt a (by simp)) (fun i hi => hlt i (by simp [hi])) haQ
        (fun i hi => hb i (by simp [hi]))]

theorem IsCyclicallyHighest.fresh_mul {k : ℕ} {w : Word N → ℂ} (hw : IsCyclicallyHighest k w)
    (hN : 6 ≤ N) {P Q : Pattern} {a : ℕ} (hk : (P ++ a :: Q).length = k)
    (hlt : ∀ i ∈ P ++ a :: Q, i < 6) (haP : a ∉ P) (haQ : a ∉ Q) :
    (N - (P ++ Q).toFinset.card) * w ((P ++ a :: Q).map (label hN)) =
      - ∑ b ∈ (P ++ Q).toFinset, w ((P ++ b :: Q).map (label hN)) :=
  General.fresh_mul hw.map_perm hN hk hlt haP haQ
    (hw.cap_at (by simp at hk ⊢; omega))

theorem card_toFinset_insert {P Q : Pattern} {a : ℕ} (haP : a ∉ P) (haQ : a ∉ Q) :
    (P ++ a :: Q).toFinset.card = (P ++ Q).toFinset.card + 1 := by
  rw [← Finset.card_insert_of_notMem (a := a) (s := (P ++ Q).toFinset) (by simp [haP, haQ])]
  congr 1
  ext i
  simp

theorem card_toFinset_replace {P Q : Pattern} {b : ℕ} (hb : b ∈ (P ++ Q).toFinset) :
    (P ++ b :: Q).toFinset.card = (P ++ Q).toFinset.card := by
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hb ⊢
  constructor
  · rintro (h | rfl | h) <;> tauto
  · tauto

theorem pattern_induction {R : Pattern → Prop} (notReduced : ∀ p, ¬ cyclicallyReduced p → R p)
    (basic : ∀ p, cyclicallyReduced p → pivot p = none → R p)
    (step : ∀ p P a Q, cyclicallyReduced p → pivot p = some (P, a, Q) →
      (∀ b ∈ (P ++ Q).toFinset, R (P ++ b :: Q)) → R p) (p : Pattern) : R p := by
  induction h : p.toFinset.card using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hp : cyclicallyReduced p
    · rcases hpivot : pivot p with _ | ⟨P, a, Q⟩
      · exact basic p hp hpivot
      · obtain ⟨hsplit, haP, haQ⟩ := pivotFrom_eq_some hpivot
        rw [List.nil_append] at hsplit
        refine step p P a Q hp hpivot fun b hb => ih _ ?_ _ rfl
        rw [card_toFinset_replace hb, ← h, hsplit, card_toFinset_insert haP haQ]
        exact Nat.lt_succ_self _
    · exact notReduced p hp

theorem exists_pattern (hN : 6 ≤ N) {I : Word N} (hI : I.length ≤ 6) :
    ∃ (p : Pattern) (σ : Equiv.Perm (Fin N)), p.length = I.length ∧ (∀ i ∈ p, i < 6) ∧
      (p.map (label hN)).map σ = I := by
  have hlt : ∀ a : {a // a ∈ I}, I.idxOf a.1 < 6 := fun a =>
    (List.idxOf_lt_length_of_mem a.2).trans_le hI
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun a : {a // a ∈ I} => label hN (I.idxOf a.1)) (fun a => a.1)
    (fun a b h => Subtype.ext ((List.idxOf_inj a.2).1 ((label_inj hN (hlt a) (hlt b)).1 h)))
    Subtype.val_injective
  refine ⟨I.map I.idxOf, σ, by simp, fun i hi => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi
    exact hlt ⟨a, ha⟩
  · rw [List.map_map, List.map_map]
    exact (List.map_congr_left fun a ha => hσ ⟨a, ha⟩).trans (List.map_id' I)

theorem IsCyclicallyHighest.eq_zero {k : ℕ} {w : Word N → ℂ} (hw : IsCyclicallyHighest k w)
    (hN : 6 ≤ N) (hk : 2 ≤ k) (hk6 : k ≤ 6)
    (h : ∀ p : Pattern, p.length = k → (∀ i ∈ p, i < 6) → cyclicallyReduced p → pivot p = none →
      w (p.map (label hN)) = 0) {I : Word N} (hI : I.length = k) : w I = 0 := by
  obtain ⟨p, σ, hp, hlt, rfl⟩ := exists_pattern hN (hI.trans_le hk6)
  rw [hw.map_perm σ _ (by simpa using hI)]
  replace hI : p.length = k := hp.trans hI
  clear hp
  induction p using pattern_induction with
  | notReduced p hp => exact hw.eq_zero_of_not_reduced hN hI hk hp
  | basic p hp hpivot => exact h p hI hlt hp hpivot
  | step p P a Q _ hpivot ih =>
    obtain ⟨hsplit, haP, haQ⟩ := pivotFrom_eq_some hpivot
    rw [List.nil_append] at hsplit
    subst hsplit
    have hmul := hw.fresh_mul hN hI hlt haP haQ
    rw [Finset.sum_eq_zero fun b hb => ih b hb (fun i hi => ?_) (by simpa using hI),
      neg_zero] at hmul
    · refine (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 ?_)
      have : (P ++ Q).toFinset.card < N :=
        ((P ++ Q).toFinset_card_le.trans_lt (by simp at hI ⊢; omega)).trans_le hk6 |>.trans_le hN
      exact_mod_cast this.ne'
    · simp only [List.mem_append, List.mem_cons, List.mem_toFinset] at hi hb hlt
      rcases hi with hi | rfl | hi
      · exact hlt i (.inl hi)
      · exact hlt i (by tauto)
      · exact hlt i (.inr (.inr hi))

theorem same_pattern {k : ℕ} {w : Word N → ℂ}
    (hw : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → w (I.map σ) = w I) (hN : 6 ≤ N)
    {m : ℕ} (hm : m ≤ 6) {g : Fin m → ℕ} (hg : Function.Injective g)
    (hlt : ∀ i, g i < 6) {q : List (Fin m)} (hq : q.length = k) :
    w ((q.map g).map (label hN)) = w ((q.map Fin.val).map (label hN)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : Fin m => label hN i.1)
    (fun i => label hN (g i))
    (fun i j h => Fin.ext ((label_inj hN (i.2.trans_le hm) (j.2.trans_le hm)).1 h))
    (fun i j h => hg ((label_inj hN (hlt i) (hlt j)).1 h))
  rw [← hw σ ((q.map Fin.val).map (label hN)) (by simpa using hq)]
  simp only [List.map_map]
  exact congrArg w (List.map_congr_left fun i _ => (hσ i).symm)

abbrev Coefficients := ℤ × ℤ × ℤ × ℤ × ℤ

def basicCoefficients : Pattern → Coefficients
  | [a, b, c, d, e, _] =>
    if a = c then if b = d then (1, 0, 0, 0, 0) else (0, 0, 1, 0, 0)
    else if a = d then if b = e then (0, 1, 0, 0, 0) else (0, 0, 0, 1, 0)
    else (0, 0, 0, 0, 1)
  | _ => 0

def coefficients : ℕ → Pattern → Coefficients
  | 0, _ => 0
  | n + 1, p =>
    if cyclicallyReduced p then
      match pivot p with
      | none => basicCoefficients p
      | some (P, _, Q) => -((P ++ Q).dedup.map fun b => coefficients n (P ++ b :: Q)).sum
    else 0

def combine (c : Coefficients) (ω : Fin 5 → ℂ) : ℂ :=
  c.1 * ω 0 + c.2.1 * ω 1 + c.2.2.1 * ω 2 + c.2.2.2.1 * ω 3 + c.2.2.2.2 * ω 4

def scale (N : ℕ) (m : ℕ) : ℂ := ∏ j ∈ Finset.Ico 2 m, ((N : ℂ) - j)

theorem scale_succ {m : ℕ} (hm : 2 ≤ m) : scale N (m + 1) = scale N m * (N - m) :=
  Finset.prod_Ico_succ_top hm _

def basicValues (hN : 6 ≤ N) (w : Word N → ℂ) : Fin 5 → ℂ :=
  ![w (List.map (label hN) [0, 1, 0, 1, 0, 1]),
    (N - 2) * w (List.map (label hN) [0, 1, 2, 0, 1, 2]),
    (N - 2) * w (List.map (label hN) [0, 1, 0, 2, 1, 2]),
    (N - 2) * w (List.map (label hN) [0, 1, 2, 0, 2, 1]),
    (N - 2) * w (List.map (label hN) [0, 1, 2, 1, 0, 2])]

theorem combine_neg (c : Coefficients) (ω : Fin 5 → ℂ) : combine (-c) ω = -combine c ω := by
  simp only [combine, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

theorem combine_sum {ι : Type*} (l : List ι) (f : ι → Coefficients) (ω : Fin 5 → ℂ) :
    combine (l.map f).sum ω = (l.map fun i => combine (f i) ω).sum := by
  induction l with
  | nil => simp [combine]
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp only [combine, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem exists_eq_six {α : Type*} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  match l, h with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

theorem IsCyclicallyHighest.basic_value {w : Word N → ℂ} (hw : IsCyclicallyHighest 6 w)
    (hN : 6 ≤ N) {p : Pattern} (hp : p.length = 6) (hlt : ∀ i ∈ p, i < 6)
    (hred : cyclicallyReduced p) (hpivot : pivot p = none) :
    scale N p.toFinset.card * w (p.map (label hN)) =
      combine (basicCoefficients p) (basicValues hN w) := by
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_eq_six hp
  have hnot : ∀ P x Q, [a, b, c, d, e, f] = P ++ x :: Q → x ∈ P ∨ x ∈ Q := fun P x Q h => by
    simpa using pivotFrom_eq_none hpivot h
  have ha := hnot [] a _ rfl
  have hb := hnot [a] b _ rfl
  have hc := hnot [a, b] c _ rfl
  have hd := hnot [a, b, c] d _ rfl
  have he := hnot [a, b, c, d] e _ rfl
  have hf := hnot [a, b, c, d, e] f _ rfl
  simp only [cyclicallyReduced, List.isChain_cons_cons, List.isChain_singleton, List.head?_cons,
    List.getLast?_cons_cons, List.getLast?_singleton, List.mem_cons, List.not_mem_nil, or_false,
    false_or, ne_eq, Option.some.injEq, and_true] at hred ha hb hc hd he hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlt
  have key : (c = a ∧ d = b ∧ e = a ∧ f = b) ∨ (c ≠ a ∧ c ≠ b ∧ ((d = a ∧ e = b ∧ f = c) ∨
      (d = a ∧ e = c ∧ f = b) ∨ (d = b ∧ e = a ∧ f = c))) ∨
      (c = a ∧ d ≠ a ∧ d ≠ b ∧ e = b ∧ f = d) := by
    grind
  have hab : a ≠ b := hred.1.1
  rcases key with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hca, hcb, h⟩ | ⟨rfl, hda, hdb, rfl, rfl⟩
  · have hg : Function.Injective ![e, f] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have hw' := same_pattern hw.map_perm hN (by norm_num) hg (by simp [Fin.forall_fin_two, hlt])
      (q := [0, 1, 0, 1, 0, 1]) rfl
    have hcard : [e, f, e, f, e, f].toFinset.card = 2 := by simp [hab]
    simp at hw'
    rw [hcard]
    simp [scale, basicCoefficients, combine, basicValues, hw']
  · have hg : Function.Injective ![a, b, c] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have hg' : ∀ i, ![a, b, c] i < 6 := by simp [Fin.forall_fin_succ, hlt]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hw' := same_pattern hw.map_perm hN (by norm_num) hg hg' (q := [0, 1, 2, 0, 1, 2]) rfl
      have hcard : [d, e, f, d, e, f].toFinset.card = 3 := by simp [*]
      simp at hw'
      rw [hcard]
      simp [scale, basicCoefficients, combine, basicValues, hw', Ne.symm hca]
    · have hw' := same_pattern hw.map_perm hN (by norm_num) hg hg' (q := [0, 1, 2, 0, 2, 1]) rfl
      have hcard : [d, f, e, d, e, f].toFinset.card = 3 := by simp [*]
      simp at hw'
      rw [hcard]
      simp [scale, basicCoefficients, combine, basicValues, hw', Ne.symm hca, Ne.symm hcb]
    · have hw' := same_pattern hw.map_perm hN (by norm_num) hg hg' (q := [0, 1, 2, 1, 0, 2]) rfl
      have hcard : [e, d, f, d, e, f].toFinset.card = 3 := by simp [*]
      simp at hw'
      rw [hcard]
      simp [scale, basicCoefficients, combine, basicValues, hw', Ne.symm hca, hab]
  · have hg : Function.Injective ![c, e, f] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    have hg' : ∀ i, ![c, e, f] i < 6 := by simp [Fin.forall_fin_succ, hlt]
    have hw' := same_pattern hw.map_perm hN (by norm_num) hg hg' (q := [0, 1, 0, 2, 1, 2]) rfl
    have hcard : [c, e, c, f, e, f].toFinset.card = 3 := by simp [*, Ne.symm hda, Ne.symm hdb]
    simp at hw'
    rw [hcard]
    simp [scale, basicCoefficients, combine, basicValues, hw', Ne.symm hdb]

theorem two_le_card_of_reduced {P Q : Pattern} {a : ℕ} (hlen : P.length + Q.length = 5)
    (h : cyclicallyReduced (P ++ a :: Q)) : 2 ≤ (P ++ Q).toFinset.card := by
  have hchain := h.1
  refine Finset.one_lt_card.2 ?_
  rcases P with _ | ⟨b, _ | ⟨c, P⟩⟩
  · rcases Q with _ | ⟨b, _ | ⟨c, Q⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨b, by simp, c, by simp, by simp at hchain; tauto⟩
  · rcases Q with _ | ⟨c, _ | ⟨d, Q⟩⟩
    · simp at hlen
    · simp at hlen
    · exact ⟨c, by simp, d, by simp, by simp at hchain; tauto⟩
  · exact ⟨b, by simp, c, by simp, by simp at hchain; tauto⟩

theorem IsCyclicallyHighest.value {w : Word N → ℂ} (hw : IsCyclicallyHighest 6 w)
    (hN : 6 ≤ N) {p : Pattern} (hp : p.length = 6) (hlt : ∀ i ∈ p, i < 6) {n : ℕ}
    (hn : p.toFinset.card ≤ n) :
    scale N p.toFinset.card * w (p.map (label hN)) =
      combine (coefficients n p) (basicValues hN w) := by
  induction p using pattern_induction generalizing n with
  | notReduced p hred =>
    rw [hw.eq_zero_of_not_reduced hN hp (by norm_num) hred, mul_zero]
    cases n <;> simp [coefficients, hred, combine]
  | basic p hred hpivot =>
    obtain _ | n := n
    · obtain rfl : p = [] := by simpa using hn
      simp at hp
    rw [hw.basic_value hN hp hlt hred hpivot]
    simp [coefficients, hred, hpivot]
  | step p P a Q hred hpivot ih =>
    obtain ⟨hsplit, haP, haQ⟩ := pivotFrom_eq_some hpivot
    rw [List.nil_append] at hsplit
    obtain _ | n := n
    · rw [hsplit, card_toFinset_insert haP haQ] at hn
      omega
    have hcoeff : coefficients (n + 1) p =
        -((P ++ Q).dedup.map fun b => coefficients n (P ++ b :: Q)).sum := by
      simp [coefficients, hred, hpivot]
    rw [hcoeff, combine_neg, combine_sum]
    clear hcoeff hpivot
    subst hsplit
    have hmul := hw.fresh_mul hN hp hlt haP haQ
    rw [card_toFinset_insert haP haQ] at hn ⊢
    have hcard : 2 ≤ (P ++ Q).toFinset.card := by
      exact two_le_card_of_reduced (by simp at hp; omega) hred
    rw [scale_succ hcard, mul_assoc, hmul, mul_neg, Finset.mul_sum, ← List.toFinset_dedup,
      List.sum_toFinset _ (List.nodup_dedup _)]
    refine congrArg (fun l => -List.sum l) (List.map_congr_left fun b hb => ?_)
    have hb : b ∈ (P ++ Q).toFinset := by simpa using hb
    rw [← ih b hb (by simpa using hp) (fun i hi => ?_) (by rw [card_toFinset_replace hb]; omega),
      card_toFinset_replace hb, List.toFinset_dedup]
    simp only [List.mem_append, List.mem_cons, List.mem_toFinset] at hi hb hlt
    rcases hi with hi | rfl | hi
    · exact hlt i (.inl hi)
    · exact hlt i (by tauto)
    · exact hlt i (.inr (.inr hi))

def extensions : ℕ → ℕ → List (Pattern × ℕ)
  | m, 0 => [([], m)]
  | m, r + 1 => ((List.range m).flatMap fun i =>
      (extensions m r).map fun t => (i :: t.1, t.2)) ++
        (extensions (m + 1) r).map fun t => (m :: t.1, t.2)

theorem mem_extensions {m r : ℕ} {t : Pattern × ℕ} (h : t ∈ extensions m r) :
    m ≤ t.2 ∧ t.1.length = r ∧ ∀ i ∈ t.1, i < m + r := by
  induction r generalizing m t with
  | zero => simp_all [extensions]
  | succ r ih =>
    simp only [extensions, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, hi, s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨hle, hlen, hlt⟩ := ih hs
      exact ⟨hle, by simp [hlen], by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, fun j hj => by have := hlt j hj; omega⟩⟩
    · obtain ⟨hle, hlen, hlt⟩ := ih hs
      exact ⟨(Nat.le_succ m).trans hle, by simp [hlen], by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, fun j hj => by have := hlt j hj; omega⟩⟩

def freshCount (N m l : ℕ) : ℂ := ∏ j ∈ Finset.Ico m l, ((N : ℂ) - j)

theorem sum_words_map (σ : Equiv.Perm (Fin N)) (r : ℕ) (F : Word N → ℂ) :
    ∑ K ∈ words N r, F (K.map σ) = ∑ K ∈ words N r, F K :=
  Finset.sum_nbij' (List.map σ) (List.map σ.symm) (by simp [mem_words]) (by simp [mem_words])
    (by simp) (by simp) (by simp)

theorem sum_words_eq_sum_extensions (hN : 6 ≤ N) {m r : ℕ} (hmr : m + r ≤ 6) (F : Word N → ℂ)
    (hF : ∀ σ : Equiv.Perm (Fin N), (∀ i < m, σ (label hN i) = label hN i) →
      ∀ K, K.length = r → F (K.map σ) = F K) :
    ∑ K ∈ words N r, F K =
      ((extensions m r).map fun t => freshCount N m t.2 * F (t.1.map (label hN))).sum := by
  induction r generalizing m F with
  | zero => simp [sum_words_zero, extensions, freshCount]
  | succ r ih =>
    have hfresh : ∀ a, (∀ i ∈ Finset.range m, a ≠ label hN i) →
        ∑ K ∈ words N r, F (a :: K) = ∑ K ∈ words N r, F (label hN m :: K) := by
      intro a ha
      rw [← sum_words_map (Equiv.swap (label hN m) a) r fun K => F (a :: K)]
      refine Finset.sum_congr rfl fun K hK => ?_
      have := hF (Equiv.swap (label hN m) a) (fun i hi => Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := (label_inj hN (by omega) (by omega)).1 h; omega)
        (ha i (Finset.mem_range.2 hi)).symm) (label hN m :: K) (by simpa using mem_words.1 hK)
      simpa only [List.map_cons, Equiv.swap_apply_left] using this
    rw [sum_words_succ, sum_eq_sum_label_add_fresh hN _ (D := Finset.range m)
      (fun i hi => by have := Finset.mem_range.1 hi; omega) _ hfresh, Finset.card_range,
      extensions, List.map_append, List.sum_append]
    congr 1
    · rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine congrArg List.sum (List.map_congr_left (l := List.range m) fun i hi => ?_)
      rw [ih (m := m) (by omega) _ fun σ hσ K hK => ?_]
      · simp [Function.comp_def]
      · have := hF σ hσ (label hN i :: K) (by simp [hK])
        rwa [List.map_cons, hσ i (List.mem_range.1 hi)] at this
    · rw [ih (m := m + 1) (by omega) _ fun σ hσ K hK => ?_]
      · rw [← List.sum_map_mul_left, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
        have hle := (mem_extensions ht).1
        simp only [Function.comp, freshCount, List.map_cons]
        rw [Finset.prod_eq_prod_Ico_succ_bot (a := m) (b := t.2) (by omega)]
        ring
      · have := hF σ (fun i hi => hσ i (by omega)) (label hN m :: K) (by simp [hK])
        rwa [List.map_cons, hσ m (by omega)] at this

def gram (w w' : Word N → ℂ) (I J : Word N) : ℂ := ∑ K ∈ words N 3, w (I ++ K) * w' (J ++ K)

abbrev CoefficientMatrix :=
  Coefficients × Coefficients × Coefficients × Coefficients × Coefficients

instance : DecidableEq Coefficients := inferInstance

instance : DecidableEq CoefficientMatrix := inferInstanceAs (DecidableEq
  (Coefficients × Coefficients × Coefficients × Coefficients × Coefficients))

def outer (c c' : Coefficients) : CoefficientMatrix :=
  (c.1 • c', c.2.1 • c', c.2.2.1 • c', c.2.2.2.1 • c', c.2.2.2.2 • c')

def bilinear (M : CoefficientMatrix) (ω ω' : Fin 5 → ℂ) : ℂ :=
  ω 0 * combine M.1 ω' + ω 1 * combine M.2.1 ω' + ω 2 * combine M.2.2.1 ω' +
    ω 3 * combine M.2.2.2.1 ω' + ω 4 * combine M.2.2.2.2 ω'

theorem bilinear_outer (c c' : Coefficients) (ω ω' : Fin 5 → ℂ) :
    bilinear (outer c c') ω ω' = combine c ω * combine c' ω' := by
  simp only [bilinear, outer, combine, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul]
  ring

theorem bilinear_add (M M' : CoefficientMatrix) (ω ω' : Fin 5 → ℂ) :
    bilinear (M + M') ω ω' = bilinear M ω ω' + bilinear M' ω ω' := by
  simp only [bilinear, combine, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

abbrev LetterCounts := ℕ × ℕ × ℕ

def letterCounts (p q : Pattern) (t : Pattern × ℕ) : LetterCounts :=
  (t.2, (p ++ t.1).toFinset.card, (q ++ t.1).toFinset.card)

def gramMatrix (m : ℕ) (p q : Pattern) (s : LetterCounts) : CoefficientMatrix :=
  (((extensions m 3).filter fun t => letterCounts p q t = s).map fun t =>
    outer (coefficients 6 (p ++ t.1)) (coefficients 6 (q ++ t.1))).sum

noncomputable def gramWeight (N m : ℕ) (s : LetterCounts) : ℂ :=
  freshCount N m s.1 / (scale N s.2.1 * scale N s.2.2)

theorem scale_ne_zero (hN : 6 ≤ N) {m : ℕ} (hm : m ≤ 6) : scale N m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 (by
    have := Finset.mem_Ico.1 hj
    exact_mod_cast (show N ≠ j by omega))

theorem sum_eq_sum_fiber {ι κ : Type*} [DecidableEq κ] (l : List ι) (S : Finset κ) (key : ι → κ)
    (hkey : ∀ t ∈ l, key t ∈ S) (g : κ → ℂ) (M : ι → CoefficientMatrix) (ω ω' : Fin 5 → ℂ) :
    (l.map fun t => g (key t) * bilinear (M t) ω ω').sum =
      ∑ s ∈ S, g s * bilinear ((l.filter fun t => key t = s).map M).sum ω ω' := by
  induction l with
  | nil => simp [bilinear, combine]
  | cons t l ih =>
    have hstep : ∀ s ∈ S, g s * bilinear (((t :: l).filter fun t => key t = s).map M).sum ω ω' =
        (if key t = s then g s * bilinear (M t) ω ω' else 0) +
          g s * bilinear ((l.filter fun t => key t = s).map M).sum ω ω' := by
      intro s _
      by_cases h : key t = s <;> simp [h, bilinear_add, mul_add]
    rw [List.map_cons, List.sum_cons, ih fun s hs => hkey s (by simp [hs]),
      Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (hkey t (by simp))]

theorem gram_eq {w w' : Word N → ℂ} (hw : IsCyclicallyHighest 6 w) (hw' : IsCyclicallyHighest 6 w')
    (hN : 6 ≤ N) {m : ℕ} (hm : m ≤ 3) {p q : Pattern} (hp : p.length = 3) (hq : q.length = 3)
    (hpm : ∀ i ∈ p, i < m) (hqm : ∀ i ∈ q, i < m) (S : Finset LetterCounts)
    (hS : ∀ t ∈ extensions m 3, letterCounts p q t ∈ S) :
    gram w w' (p.map (label hN)) (q.map (label hN)) = ∑ s ∈ S, gramWeight N m s *
      bilinear (gramMatrix m p q s) (basicValues hN w) (basicValues hN w') := by
  have hfix : ∀ {p : Pattern}, (∀ i ∈ p, i < m) → ∀ σ : Equiv.Perm (Fin N),
      (∀ i < m, σ (label hN i) = label hN i) →
        (p.map (label hN)).map σ = p.map (label hN) := fun hp σ hσ => by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => hσ i (hp i hi)
  have hvalue : ∀ {w : Word N → ℂ}, IsCyclicallyHighest 6 w → ∀ {p : Pattern}, p.length = 3 →
      (∀ i ∈ p, i < m) → ∀ t ∈ extensions m 3, w (p.map (label hN) ++ t.1.map (label hN)) =
        combine (coefficients 6 (p ++ t.1)) (basicValues hN w) /
          scale N (p ++ t.1).toFinset.card := by
    intro w hw p hp hpm t ht
    obtain ⟨-, hlen, hlt⟩ := mem_extensions ht
    have hcard : (p ++ t.1).toFinset.card ≤ 6 :=
      (List.toFinset_card_le _).trans_eq (by simp [hp, hlen])
    rw [eq_div_iff (scale_ne_zero hN hcard), mul_comm, ← List.map_append]
    refine hw.value hN (by simp [hp, hlen]) (fun i hi => ?_) hcard
    rcases List.mem_append.1 hi with hi | hi
    · have := hpm i hi; omega
    · have := hlt i hi; omega
  rw [gram, sum_words_eq_sum_extensions hN (m := m) (by omega) _ fun σ hσ K hK => ?_]
  · simp only [gramMatrix]
    rw [← sum_eq_sum_fiber (extensions m 3) S (letterCounts p q) hS (gramWeight N m)
      (fun t => outer (coefficients 6 (p ++ t.1)) (coefficients 6 (q ++ t.1)))]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [bilinear_outer, hvalue hw hp hpm t ht, hvalue hw' hq hqm t ht]
    simp only [gramWeight, letterCounts]
    ring
  · rw [← hw.map_perm σ (p.map (label hN) ++ K) (by simp [hp, hK]),
      ← hw'.map_perm σ (q.map (label hN) ++ K) (by simp [hq, hK]), List.map_append,
      List.map_append, hfix hpm σ hσ, hfix hqm σ hσ]

abbrev Template (N : ℕ) := List (Fin N ⊕ Fin 4)

def holes (τ : Template N) : List (Fin 4) := τ.filterMap Sum.getRight?

def fill (g : Fin 4 → Fin N) (τ : Template N) : Word N := τ.map (Sum.elim id g)

def crossing (f : Word N → ℂ) (a a' b b' : Fin N) (τ : Template N) : ℂ :=
  f (fill ![a, b, a, b] τ) - f (fill ![a, b, a, b'] τ) - f (fill ![a, b, a', b] τ) +
    f (fill ![a, b, a', b'] τ)

theorem single_append {E : Type*} [AddCommGroup E] (f : Word N → E) (P Q : Word N) (a : Fin N) :
    single P.length f (P ++ a :: Q) = f (P ++ Q) := by
  induction P generalizing f with
  | nil => simp
  | cons i P ih => simpa using ih fun J => f (i :: J)

theorem dup_append {E : Type*} [AddCommGroup E] (f : Word N → E) (P Q : Word N) (a b : Fin N) :
    dup P.length f (P ++ a :: b :: Q) = if a = b then f (P ++ a :: Q) else 0 := by
  induction P generalizing f with
  | nil => simp
  | cons i P ih => simpa using ih fun J => f (i :: J)

theorem holes_append (P Q : Template N) : holes (P ++ Q) = holes P ++ holes Q :=
  List.filterMap_append

theorem holes_inl (c : Fin N) (Q : Template N) : holes (.inl c :: Q) = holes Q := rfl

theorem holes_inr (i : Fin 4) (Q : Template N) : holes (.inr i :: Q) = i :: holes Q := rfl

theorem mem_holes {τ : Template N} {i : Fin 4} : i ∈ holes τ ↔ .inr i ∈ τ := by
  simp [holes]

theorem fill_congr {g g' : Fin 4 → Fin N} {τ : Template N} (h : ∀ i, .inr i ∈ τ → g i = g' i) :
    fill g τ = fill g' τ :=
  List.map_congr_left fun t ht => by
    cases t with
    | inl c => rfl
    | inr i => exact h i ht

section Crossing

variable {a a' b b' : Fin N} {k : ℕ} {f : Word N → ℂ} {τ : Template N}

theorem fill_map_swap {c c' : Fin N} {g g' : Fin 4 → Fin N}
    (hτ : ∀ d, .inl d ∈ τ → d ≠ c ∧ d ≠ c')
    (hg : ∀ i, .inr i ∈ τ → Equiv.swap c c' (g i) = g' i) :
    (fill g τ).map (Equiv.swap c c') = fill g' τ := by
  rw [fill, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  cases t with
  | inl d => exact Equiv.swap_apply_of_ne_of_ne (hτ d ht).1 (hτ d ht).2
  | inr i => exact hg i ht

theorem crossing_eq_zero_of_missing (hf : IsNoncrossing k f) (hk : τ.length = k)
    (hletters : [a, a', b, b'].Nodup) (hτ : ∀ d, .inl d ∈ τ → d ∉ [a, a', b, b'])
    {i : Fin 4} (hi : i ∉ holes τ) : crossing f a a' b b' τ = 0 := by
  have hlen : ∀ g, (fill g τ).length = k := fun g => by simp [fill, hk]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hletters hτ
  obtain ⟨⟨haa, hab, hab'⟩, ⟨ha'b, ha'b'⟩, hbb, -⟩ := hletters
  rw [mem_holes] at hi
  have hswap : ∀ {c c' : Fin N} {g g' : Fin 4 → Fin N}, (∀ d, .inl d ∈ τ → d ≠ c ∧ d ≠ c') →
      (∀ i, .inr i ∈ τ → Equiv.swap c c' (g i) = g' i) → f (fill g' τ) = f (fill g τ) :=
    fun h h' => by rw [← fill_map_swap h h', hf.map_perm _ (hlen _)]
  have hA : ∀ d, .inl d ∈ τ → d ≠ a ∧ d ≠ a' := fun d hd => by have := hτ d hd; tauto
  have hB : ∀ d, .inl d ∈ τ → d ≠ b ∧ d ≠ b' := fun d hd => by have := hτ d hd; tauto
  have hba : Equiv.swap a a' b = b := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm ha'b)
  have hba' : Equiv.swap a a' b' = b' := Equiv.swap_apply_of_ne_of_ne (Ne.symm hab') (Ne.symm ha'b')
  have hab₁ : Equiv.swap b b' a = a := Equiv.swap_apply_of_ne_of_ne hab hab'
  have hab₂ : Equiv.swap b b' a' = a' := Equiv.swap_apply_of_ne_of_ne ha'b ha'b'
  rw [crossing]
  fin_cases i
  · rw [hswap (g := ![a, b, a, b]) (g' := ![a, b, a', b]) hA,
      hswap (g := ![a, b, a, b']) (g' := ![a, b, a', b']) hA]
    · ring
    all_goals intro i h; fin_cases i <;> simp_all
  · rw [hswap (g := ![a, b, a, b]) (g' := ![a, b, a, b']) hB,
      hswap (g := ![a, b, a', b]) (g' := ![a, b, a', b']) hB]
    · ring
    all_goals intro i h; fin_cases i <;> simp_all
  · rw [fill_congr (g := ![a, b, a', b]) (g' := ![a, b, a, b]),
      fill_congr (g := ![a, b, a', b']) (g' := ![a, b, a, b'])]
    · ring
    all_goals intro i h; fin_cases i <;> simp_all
  · rw [fill_congr (g := ![a, b, a, b']) (g' := ![a, b, a, b]),
      fill_congr (g := ![a, b, a', b']) (g' := ![a, b, a', b])]
    · ring
    all_goals intro i h; fin_cases i <;> simp_all

theorem crossing_congr {f f' : Word N → ℂ} {τ : Template N} (c : ℂ) {τ' : Template N}
    (h : ∀ g ∈ ({![a, b, a, b], ![a, b, a, b'], ![a, b, a', b], ![a, b, a', b']} :
      Set (Fin 4 → Fin N)), f (fill g τ) = c * f' (fill g τ')) :
    crossing f a a' b b' τ = c * crossing f' a a' b b' τ' := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  rw [crossing, crossing, h₁, h₂, h₃, h₄]
  ring

theorem exists_split_at {α : Type*} {x : ℕ} {l : List α} (h : x < l.length) :
    ∃ P t Q, l = P ++ t :: Q ∧ P.length = x :=
  ⟨l.take x, l[x], l.drop (x + 1), by simp, by simp; omega⟩

theorem crossing_eq_zero (hf : IsNoncrossing k f) (hk : τ.length = k)
    (hletters : [a, a', b, b'].Nodup) (hτ : ∀ d, .inl d ∈ τ → d ∉ [a, a', b, b'])
    (hholes : holes τ = [0, 1, 2, 3]) : crossing f a a' b b' τ = 0 := by
  induction hf generalizing τ with
  | unit => simp [crossing]
  | zero => simp [crossing]
  | @single k x f hx hf ih =>
    obtain ⟨P, t, Q, rfl, rfl⟩ := exists_split_at (show x < τ.length by omega)
    rw [crossing_congr (f' := f) (τ' := P ++ Q) 1 fun g _ => by
      simpa [fill] using single_append f (fill g P) (fill g Q) (Sum.elim id g t), one_mul]
    have hk' : (P ++ Q).length = k := by simp at hk ⊢; omega
    have hτ' : ∀ d, .inl d ∈ P ++ Q → d ∉ [a, a', b, b'] := fun d hd =>
      hτ d (by simp at hd ⊢; tauto)
    cases t with
    | inl c => exact ih hk' hτ' (by simpa only [holes_append, holes_inl] using hholes)
    | inr i =>
      refine crossing_eq_zero_of_missing hf hk' hletters hτ' (i := i) fun hi => ?_
      have hnodup : (holes (P ++ .inr i :: Q)).Nodup := by rw [hholes]; decide
      rw [holes_append] at hnodup hi
      exact (List.nodup_cons.1 (List.nodup_middle.1 hnodup)).1 hi
  | @dup k x f hx hf ih =>
    obtain ⟨P, t, Q', rfl, rfl⟩ := exists_split_at (show x < τ.length by omega)
    obtain ⟨t', Q, rfl⟩ : ∃ t' Q, Q' = t' :: Q :=
      List.exists_cons_of_length_pos (by simp at hk; omega)
    have hdup : ∀ g, dup P.length f (fill g (P ++ t :: t' :: Q)) =
        if Sum.elim id g t = Sum.elim id g t' then f (fill g (P ++ t :: Q)) else 0 := fun g => by
      simpa [fill] using dup_append f (fill g P) (fill g Q) (Sum.elim id g t) (Sum.elim id g t')
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hletters hτ
    have hvanish : (∀ g ∈ ({![a, b, a, b], ![a, b, a, b'], ![a, b, a', b], ![a, b, a', b']} :
        Set (Fin 4 → Fin N)), Sum.elim id g t ≠ Sum.elim id g t') →
        crossing (dup P.length f) a a' b b' (P ++ t :: t' :: Q) = 0 := fun h => by
      rw [crossing_congr (f' := f) (τ' := []) 0 fun g hg => by
        rw [hdup, zero_mul]; exact ite_eq_right (h g hg), zero_mul]
    obtain ⟨⟨haa, hab, hab'⟩, ⟨ha'b, ha'b'⟩, hbb, -⟩ := hletters
    rcases t with c | i <;> rcases t' with c' | j
    · have hk' : (P ++ .inl c :: Q).length = k := by simp at hk ⊢; omega
      have := ih hk' (fun d hd => by simpa using hτ d (by simp at hd ⊢; tauto))
        (by simpa only [holes_append, holes_inl] using hholes)
      rw [crossing_congr (f' := f) (τ' := P ++ .inl c :: Q) (if c = c' then 1 else 0)
        fun g _ => by rw [hdup]; by_cases h : c = c' <;> simp [h], this, mul_zero]
    · refine hvanish ?_
      have := hτ c (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      fin_cases j <;> simp <;> tauto
    · refine hvanish ?_
      have := hτ c' (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      fin_cases i <;> simp <;> tauto
    · refine hvanish ?_
      have hij : (i, j) ∈ [((0 : Fin 4), (1 : Fin 4)), (1, 2), (2, 3)] := by
        rw [holes_append, holes_inr, holes_inr] at hholes
        generalize holes P = L at hholes
        rcases L with _ | ⟨p, _ | ⟨q, _ | ⟨s, _ | ⟨_, _⟩⟩⟩⟩ <;>
          simp at hholes <;> simp [hholes]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
      fin_cases hij <;> simp [eq_comm] <;> tauto
  | add _ _ h h' =>
    have h := h hk hτ hholes
    have h' := h' hk hτ hholes
    simp only [crossing, Pi.add_apply] at h h' ⊢
    linear_combination h + h'
  | smul c _ h =>
    have h := h hk hτ hholes
    simp only [crossing, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination c * h
  | congr _ h ih =>
    rw [← ih hk hτ hholes]
    simp only [crossing]
    rw [h _ (by simpa [fill] using hk), h _ (by simpa [fill] using hk),
      h _ (by simpa [fill] using hk), h _ (by simpa [fill] using hk)]

end Crossing

end MaxQSub.General
