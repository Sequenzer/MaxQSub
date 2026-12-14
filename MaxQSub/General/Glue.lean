import MaxQSub.General.Pattern

namespace MaxQSub.General

variable {N : ℕ}

theorem isCyclicallyHighest_of_pointwise {k : ℕ} {w : Word N → ℂ} (hk : 2 ≤ k)
    (hcap : ∀ I J : Word N, I.length + J.length + 1 = k → ∑ a, w (I ++ a :: J) = 0)
    (hmerge : ∀ (I J : Word N) a, I.length + J.length + 2 = k → w (I ++ a :: a :: J) = 0)
    (hends : ∀ (I : Word N) a, I.length + 2 = k → w (a :: (I ++ [a])) = 0)
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → w (I.map σ) = w I) :
    IsCyclicallyHighest k w where
  capFree x hx I hI := by
    have hlen : (I.take x).length = x := by simp; omega
    have := cap_append w (I.take x) (I.drop x)
    rw [List.take_append_drop, hlen] at this
    rw [this]
    exact hcap _ _ (by simp; omega)
  mergeFree x hx I hI := by
    obtain ⟨P, a, Q, rfl, rfl⟩ := exists_split_at (show x < I.length by omega)
    rw [merge_append]
    exact hmerge _ _ _ (by simp at hI ⊢; omega)
  cyclic I hI := by
    obtain ⟨a, I, rfl⟩ := List.exists_cons_of_length_pos (show 0 < I.length by omega)
    simpa [MagicUnitary.rotate] using hends I a (by simp at hI ⊢; omega)
  map_perm := hperm

namespace IsCyclicallyHighest

variable {k : ℕ} {w w' : Word N → ℂ}

theorem star_comp (hw : IsCyclicallyHighest k w) (hk : 2 ≤ k) :
    IsCyclicallyHighest k fun I => star (w I) :=
  isCyclicallyHighest_of_pointwise hk (fun I J h => by rw [← star_sum, hw.cap_at h, star_zero])
    (fun I J a h => by rw [hw.merge_at h, star_zero])
    (fun I a h => by rw [hw.ends_eq h, star_zero]) fun σ I hI => by rw [hw.map_perm σ I hI]

theorem reverse_comp (hw : IsCyclicallyHighest k w) (hk : 2 ≤ k) :
    IsCyclicallyHighest k fun I => w I.reverse :=
  isCyclicallyHighest_of_pointwise hk
    (fun I J h => by simpa using hw.cap_at (I := J.reverse) (J := I.reverse) (by simp; omega))
    (fun I J a h => by simpa using hw.merge_at (I := J.reverse) (J := I.reverse) (by simp; omega))
    (fun I a h => by simpa using hw.ends_eq (I := I.reverse) (a := a) (by simpa using h))
    fun σ I hI => by rw [← List.map_reverse, hw.map_perm σ _ (by simpa using hI)]

theorem sub (hw : IsCyclicallyHighest k w) (hw' : IsCyclicallyHighest k w') (hk : 2 ≤ k) :
    IsCyclicallyHighest k (w - w') :=
  isCyclicallyHighest_of_pointwise hk
    (fun I J h => by simp [Finset.sum_sub_distrib, hw.cap_at h, hw'.cap_at h])
    (fun I J a h => by simp [hw.merge_at h, hw'.merge_at h])
    (fun I a h => by simp [hw.ends_eq h, hw'.ends_eq h])
    fun σ I hI => by simp [hw.map_perm σ I hI, hw'.map_perm σ I hI]

theorem rotate (hw : IsCyclicallyHighest k w) (hk : 2 ≤ k) :
    IsCyclicallyHighest k (MagicUnitary.rotate w) := by
  refine isCyclicallyHighest_of_pointwise hk (fun I J h => ?_) (fun I J a h => ?_)
    (fun I a h => ?_) fun σ I hI => ?_
  · cases I with
    | nil => simpa [MagicUnitary.rotate] using hw.cap_at (I := J) (J := []) (by simpa using h)
    | cons i I =>
      simpa [MagicUnitary.rotate] using
        hw.cap_at (I := I) (J := J ++ [i]) (by simp at h ⊢; omega)
  · cases I with
    | nil => simpa [MagicUnitary.rotate] using hw.ends_eq (I := J) (a := a) (by simpa using h)
    | cons i I =>
      simpa [MagicUnitary.rotate] using
        hw.merge_at (I := I) (J := J ++ [i]) (a := a) (by simp at h ⊢; omega)
  · simpa [MagicUnitary.rotate] using hw.merge_at (I := I) (J := []) (a := a) (by simpa using h)
  · rw [MagicUnitary.rotate, MagicUnitary.rotate, ← List.map_rotate,
      hw.map_perm σ _ (by simpa using hI)]

end IsCyclicallyHighest

def glue (w w' : Word N → ℂ) : Word N → ℂ := fun I =>
  gram w (fun J => w' J.reverse) (I.take 3) (I.drop 3).reverse

theorem MagicUnitary.IsFixed.glue {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A}
    {w w' : Word N → ℂ} (h : M.IsFixed 6 w) (h' : M.IsFixed 6 w') : M.IsFixed 6 (glue w w') := by
  have hcontract : ∀ {z : Word N → ℂ} {k x : ℕ}, x ≤ k → M.IsFixed (k + 2) z →
      M.IsFixed k (General.cap x (General.merge x z)) := fun hx hz =>
    (hz.merge (by omega)).cap hx
  refine (hcontract (x := 3) (by norm_num) (hcontract (x := 4) (by norm_num)
    (hcontract (x := 5) (k := 10) (by norm_num) (h.tensor h')))).congr fun I hI => ?_
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_eq_six hI
  simp [General.glue, gram, sum_words_succ, sum_words_zero, MagicUnitary.tensor]

structure IsHalfHighest (v : Word N → ℂ) : Prop where
  map_perm : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = 6 → v (I.map σ) = v I
  cap_at : ∀ I J : Word N, I.length + J.length = 5 → ∑ a, v (I ++ a :: J) = 0
  merge_at : ∀ (I J : Word N) a, I.length + J.length = 4 → I.length ≠ 2 → v (I ++ a :: a :: J) = 0

theorem gram_cap_left {w w' : Word N → ℂ} (hw : IsCyclicallyHighest 6 w) {I J q : Word N}
    (h : I.length + J.length = 2) : ∑ a, gram w w' (I ++ a :: J) q = 0 := by
  simp only [gram]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun K hK => ?_
  simp only [← Finset.sum_mul, List.append_assoc, List.cons_append]
  rw [hw.cap_at (by simp [mem_words.1 hK]; omega), zero_mul]

theorem gram_merge_left {w w' : Word N → ℂ} (hw : IsCyclicallyHighest 6 w) {I J q : Word N}
    {a : Fin N} (h : I.length + J.length = 1) : gram w w' (I ++ a :: a :: J) q = 0 :=
  Finset.sum_eq_zero fun K hK => by
    simp only [List.append_assoc, List.cons_append]
    rw [hw.merge_at (by simp [mem_words.1 hK]; omega), zero_mul]

theorem gram_comm (w w' : Word N → ℂ) (p q : Word N) : gram w w' p q = gram w' w q p :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem IsCyclicallyHighest.glue {w w' : Word N → ℂ} (hw : IsCyclicallyHighest 6 w)
    (hw' : IsCyclicallyHighest 6 w') : IsHalfHighest (glue w w') where
  map_perm σ I hI := by
    have hw' := hw'.reverse_comp (by norm_num)
    rw [General.glue, General.glue, gram, gram, ← sum_words_map σ]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hK := mem_words.1 hK
    rw [← hw.map_perm σ (I.take 3 ++ K) (by simp [hI, hK]),
      ← hw'.map_perm σ ((I.drop 3).reverse ++ K) (by simp [hI, hK])]
    simp
  cap_at I J h := by
    have hw' := hw'.reverse_comp (by norm_num)
    by_cases hI : I.length ≤ 2
    · have htake : ∀ a, (I ++ a :: J).take 3 = I ++ a :: J.take (2 - I.length) := fun a => by
        rw [List.take_append, List.take_of_length_le (by omega),
          show 3 - I.length = 2 - I.length + 1 by omega, List.take_succ_cons]
      have hdrop : ∀ a, (I ++ a :: J).drop 3 = J.drop (2 - I.length) := fun a => by
        rw [List.drop_append, List.drop_of_length_le (by omega),
          show 3 - I.length = 2 - I.length + 1 by omega, List.drop_succ_cons, List.nil_append]
      simp only [General.glue, htake, hdrop]
      exact gram_cap_left hw (by simp; omega)
    · have htake : ∀ a, (I ++ a :: J).take 3 = I.take 3 := fun a =>
        List.take_append_of_le_length (by omega)
      have hdrop : ∀ a, ((I ++ a :: J).drop 3).reverse = J.reverse ++ a :: (I.drop 3).reverse :=
        fun a => by rw [List.drop_append_of_le_length (by omega)]; simp
      simp only [General.glue, htake, hdrop, gram_comm w]
      exact gram_cap_left hw' (by simp; omega)
  merge_at I J a h hI2 := by
    have hw' := hw'.reverse_comp (by norm_num)
    by_cases hI : I.length ≤ 2
    · have htake : (I ++ a :: a :: J).take 3 = I ++ a :: a :: J.take (1 - I.length) := by
        rw [List.take_append, List.take_of_length_le (by omega),
          show 3 - I.length = 1 - I.length + 2 by omega, List.take_succ_cons, List.take_succ_cons]
      rw [General.glue, htake]
      exact gram_merge_left hw (by simp; omega)
    · have hdrop : ((I ++ a :: a :: J).drop 3).reverse =
          J.reverse ++ a :: a :: (I.drop 3).reverse := by
        rw [List.drop_append_of_le_length (by omega)]; simp
      rw [General.glue, hdrop, gram_comm]
      exact gram_merge_left hw' (by simp; omega)

def onPattern (hN : 6 ≤ N) (v : Word N → ℂ) (p : Pattern) : ℂ := v (p.map (label hN))

theorem onPattern_idxOf {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N)
    {p : Pattern} (hp : p.length = k) (hk : k ≤ 6) (hlt : ∀ i ∈ p, i < 6) :
    onPattern hN v (p.map p.idxOf) = onPattern hN v p := by
  have hidx : ∀ i : {i // i ∈ p}, p.idxOf i.1 < 6 := fun i =>
    (List.idxOf_lt_length_of_mem i.2).trans_le (hp.trans_le hk)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : {i // i ∈ p} => label hN i.1) (fun i => label hN (p.idxOf i.1))
    (fun i j h => Subtype.ext ((label_inj hN (hlt _ i.2) (hlt _ j.2)).1 h))
    (fun i j h => Subtype.ext ((List.idxOf_inj i.2).1 ((label_inj hN (hidx i) (hidx j)).1 h)))
  rw [onPattern, onPattern, ← hv σ (p.map (label hN)) (by simpa using hp), List.map_map,
    List.map_map]
  exact congrArg v (List.map_congr_left fun i hi => (hσ ⟨i, hi⟩).symm)

theorem onPattern_congr {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N) (hk : k ≤ 6)
    (p q : Pattern) (h : p.length = k ∧ (∀ i ∈ p, i < 6) ∧ (∀ i ∈ q, i < 6) ∧
      p.map p.idxOf = q.map q.idxOf) : onPattern hN v p = onPattern hN v q := by
  obtain ⟨hp, hlt, hlt', h⟩ := h
  have hq : q.length = k := by simpa [hp] using (congrArg List.length h).symm
  rw [← onPattern_idxOf hv hN hp hk hlt, h, onPattern_idxOf hv hN hq hk hlt']

theorem onPattern_fresh {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N)
    (P Q L : Pattern) (a : ℕ) (h : (P ++ a :: Q).length = k ∧ (∀ i ∈ P ++ a :: Q, i < 6) ∧
      a ∉ P ∧ a ∉ Q ∧ (P ++ Q).dedup = L)
    (hcap : ∑ c, v (P.map (label hN) ++ c :: Q.map (label hN)) = 0) :
    (N - L.length) * onPattern hN v (P ++ a :: Q) =
      -(L.map fun b => onPattern hN v (P ++ b :: Q)).sum := by
  obtain ⟨hk, hlt, haP, haQ, rfl⟩ := h
  have := fresh_mul hv hN hk hlt haP haQ hcap
  rw [← List.toFinset_dedup, List.sum_toFinset _ (List.nodup_dedup _),
    List.toFinset_card_of_nodup (List.nodup_dedup _)] at this
  exact this

theorem crossing_four {f : Word N → ℂ} (hf : IsNoncrossing 4 f) (hN : 6 ≤ N) :
    onPattern hN f [0, 1, 0, 1] - onPattern hN f [0, 1, 0, 2] - onPattern hN f [0, 1, 2, 1] +
      onPattern hN f [0, 1, 2, 3] = 0 := by
  have := crossing_eq_zero (a := label hN 0) (a' := label hN 2) (b := label hN 1)
    (b' := label hN 3) (τ := [.inr 0, .inr 1, .inr 2, .inr 3]) hf rfl (by simp [label_inj])
    (by simp) rfl
  have hperm := onPattern_congr (fun σ I => hf.map_perm σ (I := I)) hN (by norm_num)
    [0, 1, 0, 2] [0, 1, 0, 3] (by decide)
  rw [hperm]
  simpa [crossing, fill, onPattern] using this

namespace IsHalfHighest

variable {v : Word N → ℂ}

theorem relabel (hv : IsHalfHighest v) (hN : 6 ≤ N) (p q : Pattern)
    (h : p.length = 6 ∧ (∀ i ∈ p, i < 6) ∧ (∀ i ∈ q, i < 6) ∧ p.map p.idxOf = q.map q.idxOf) :
    onPattern hN v p = onPattern hN v q := onPattern_congr hv.map_perm hN le_rfl p q h

theorem fresh (hv : IsHalfHighest v) (hN : 6 ≤ N) (P Q L : Pattern) (a : ℕ)
    (h : (P ++ a :: Q).length = 6 ∧ (∀ i ∈ P ++ a :: Q, i < 6) ∧ a ∉ P ∧ a ∉ Q ∧
      (P ++ Q).dedup = L) :
    (N - L.length) * onPattern hN v (P ++ a :: Q) =
      -(L.map fun b => onPattern hN v (P ++ b :: Q)).sum :=
  onPattern_fresh hv.map_perm hN P Q L a h
    (hv.cap_at _ _ (by have := h.1; simp at this ⊢; omega))

theorem merged (hv : IsHalfHighest v) (hN : 6 ≤ N) (P Q : Pattern) (a : ℕ)
    (h : P.length + Q.length = 4 ∧ P.length ≠ 2) : onPattern hN v (P ++ a :: a :: Q) = 0 := by
  simpa [onPattern] using hv.merge_at (P.map (label hN)) (Q.map (label hN)) (label hN a)
    (by simpa using h.1) (by simpa using h.2)

theorem merge_relation (hv : IsHalfHighest v) (hN : 6 ≤ N)
    (hf : IsNoncrossing 4 (merge 0 (MagicUnitary.rotate (merge 2 v)))) :
    (N - 1) * (N - 3) * onPattern hN v [0, 1, 0, 0, 1, 0] =
      (N - 2) ^ 2 * onPattern hN v [0, 1, 2, 2, 1, 0] := by
  have hcross := crossing_four hf hN
  have h₁ := hv.fresh hN [0, 1, 0, 0] [0] [1, 0] 2 (by decide)
  have h₂ := hv.fresh hN [0, 1, 2, 2] [0] [1, 2, 0] 3 (by decide)
  have m₁ := hv.merged hN [0, 1, 0, 0] [] 0 (by decide)
  have m₂ := hv.merged hN [0, 1, 2] [0] 2 (by decide)
  have m₃ := hv.merged hN [0, 1, 2, 2] [] 0 (by decide)
  simp [onPattern, MagicUnitary.rotate] at hcross h₁ h₂ m₁ m₂ m₃ ⊢
  linear_combination (N - 2) * (N - 3) * hcross + (N - 3) * h₁ - (N - 2) * h₂ - (N - 3) * m₁ +
    (N - 2) * (m₂ + m₃)

theorem _root_.MaxQSub.General.relation_of_capped_four {f : Word N → ℂ} (hN : 6 ≤ N)
    (hf : IsNoncrossing 4 f)
    (hcap₂ : ∀ i j l, ∑ a, f [i, j, a, l] = 0) (hcap₃ : ∀ i j m, ∑ a, f [i, j, m, a] = 0)
    (hmerge : ∀ i j a, f [i, j, a, a] = 0) :
    (N ^ 2 - 3 * N + 1) * onPattern hN f [0, 1, 0, 1] + onPattern hN f [0, 1, 1, 0] = 0 := by
  have hcross := crossing_four hf hN
  have hinv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = 4 → f (I.map σ) = f I :=
    fun σ I => hf.map_perm σ
  have h₁ := onPattern_fresh hinv hN [0, 1, 0] [] [1, 0] 2 (by decide) (hcap₃ _ _ _)
  have h₂ := onPattern_fresh hinv hN [0, 1] [1] [0, 1] 2 (by decide) (hcap₂ _ _ _)
  have h₃ := onPattern_fresh hinv hN [0, 1, 2] [] [0, 1, 2] 3 (by decide) (hcap₃ _ _ _)
  have h₄ := onPattern_fresh hinv hN [0, 1] [0] [1, 0] 2 (by decide) (hcap₂ _ _ _)
  simp [onPattern, hmerge] at hcross h₁ h₂ h₃ h₄ ⊢
  linear_combination (N - 2) * (N - 3) * hcross + (N - 3) * (h₁ + h₂) - (N - 2) * h₃ + h₂ + h₄

theorem _root_.MaxQSub.General.sum_double {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = k → v (I.map σ) = v I) (hN : 6 ≤ N)
    (P Q R L : Pattern) (c : ℕ) (h : (P ++ c :: (Q ++ c :: R)).length = k ∧
      (∀ i ∈ P ++ c :: (Q ++ R), i < 6) ∧ c ∉ P ∧ c ∉ Q ∧ c ∉ R ∧ (P ++ (Q ++ R)).dedup = L) :
    ∑ a, v (P.map (label hN) ++ a :: (Q.map (label hN) ++ a :: R.map (label hN))) =
      (L.map fun b => onPattern hN v (P ++ b :: (Q ++ b :: R))).sum +
        (N - L.length) * onPattern hN v (P ++ c :: (Q ++ c :: R)) := by
  obtain ⟨hk, hlt, hP, hQ, hR, rfl⟩ := h
  simp only [List.mem_append, List.mem_cons] at hlt
  rw [sum_eq_sum_label_add_fresh hN _ (D := (P ++ (Q ++ R)).dedup.toFinset) (fun i hi => hlt i (by
    simp at hi; tauto)) (onPattern hN v (P ++ c :: (Q ++ c :: R))),
    List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_card_of_nodup (List.nodup_dedup _)]
  · simp [onPattern]
  · intro b hb
    simp only [List.mem_toFinset, List.mem_dedup, List.mem_append] at hb
    rw [onPattern, ← hv (Equiv.swap (label hN c) b) _ (by simpa using hk)]
    simp only [List.map_append, List.map_cons, Equiv.swap_apply_right]
    rw [map_swap_label hN (hlt c (by simp)) (fun i hi => hlt i (by simp [hi])) hP
        (fun i hi => hb i (by simp [hi])),
      map_swap_label hN (hlt c (by simp)) (fun i hi => hlt i (by simp [hi])) hQ
        (fun i hi => hb i (by simp [hi])),
      map_swap_label hN (hlt c (by simp)) (fun i hi => hlt i (by simp [hi])) hR
        (fun i hi => hb i (by simp [hi]))]

theorem inner_cap_relation (hv : IsHalfHighest v) (hN : 6 ≤ N)
    (hf : IsNoncrossing 4 (cap 2 (merge 2 v))) :
    (N - 2) * (N ^ 2 - 3 * N + 1) * onPattern hN v [0, 1, 2, 2, 0, 1] +
      onPattern hN v [0, 1, 0, 0, 1, 0] + (N - 2) * onPattern hN v [0, 1, 2, 2, 1, 0] = 0 := by
  have h := relation_of_capped_four hN hf
    (fun i j l => by
      simp only [cap_cons, cap_zero, merge_cons, merge_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => hv.cap_at [i, j, k, k] [l] rfl)
    (fun i j m => by
      simp only [cap_cons, cap_zero, merge_cons, merge_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => hv.cap_at [i, j, k, k, m] [] rfl)
    (fun i j a => by
      simp only [cap_cons, cap_zero, merge_cons, merge_zero]
      exact Finset.sum_eq_zero fun k _ => hv.merge_at [i, j, k, k] [] a rfl (by simp))
  have s₁ := sum_double hv.map_perm hN [0, 1] [] [0, 1] [0, 1] 2 (by decide)
  have s₂ := sum_double hv.map_perm hN [0, 1] [] [1, 0] [1, 0] 2 (by decide)
  have m₁ := hv.merged hN [0, 1, 0] [1] 0 (by decide)
  have m₂ := hv.merged hN [0] [1, 0, 1] 1 (by decide)
  have m₃ := hv.merged hN [0] [1, 1, 0] 1 (by decide)
  simp [onPattern] at h s₁ s₂ m₁ m₂ m₃ ⊢
  rw [s₁, s₂] at h
  linear_combination h - (N ^ 2 - 3 * N + 1) * (m₁ + m₂) - m₃

theorem outer_cap_relation (hv : IsHalfHighest v) (hN : 6 ≤ N)
    (hf : IsNoncrossing 4 (cap 0 (merge 0 (MagicUnitary.rotate v)))) :
    (N - 2) * (N ^ 2 - 3 * N + 1) * onPattern hN v [0, 1, 2, 1, 2, 0] +
      onPattern hN v [0, 1, 0, 0, 1, 0] + (N - 2) * onPattern hN v [0, 1, 2, 2, 1, 0] = 0 := by
  have h := relation_of_capped_four hN hf
    (fun i j l => by
      simp only [cap_zero, merge_zero, MagicUnitary.rotate]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by simpa using hv.cap_at [k, i, j] [l, k] rfl)
    (fun i j m => by
      simp only [cap_zero, merge_zero, MagicUnitary.rotate]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => by simpa using hv.cap_at [k, i, j, m] [k] rfl)
    (fun i j a => by
      simp only [cap_zero, merge_zero, MagicUnitary.rotate]
      exact Finset.sum_eq_zero fun k _ => by
        simpa using hv.merge_at [k, i, j] [k] a rfl (by simp))
  have s₁ := sum_double hv.map_perm hN [] [0, 1, 0, 1] [] [0, 1] 2 (by decide)
  have s₂ := sum_double hv.map_perm hN [] [0, 1, 1, 0] [] [1, 0] 2 (by decide)
  have e₁ := hv.relabel hN [2, 0, 1, 0, 1, 2] [0, 1, 2, 1, 2, 0] (by decide)
  have e₂ := hv.relabel hN [2, 0, 1, 1, 0, 2] [0, 1, 2, 2, 1, 0] (by decide)
  have e₃ := hv.relabel hN [1, 0, 1, 1, 0, 1] [0, 1, 0, 0, 1, 0] (by decide)
  have m₁ := hv.merged hN [] [1, 0, 1, 0] 0 (by decide)
  have m₂ := hv.merged hN [1, 0, 1, 0] [] 1 (by decide)
  have m₃ := hv.merged hN [] [1, 1, 0, 0] 0 (by decide)
  simp [onPattern, MagicUnitary.rotate] at h s₁ s₂ e₁ e₂ e₃ m₁ m₂ m₃ ⊢
  rw [s₁, s₂] at h
  linear_combination h - (N ^ 2 - 3 * N + 1) * (m₁ + m₂) - m₃ -
    (N - 2) * (N ^ 2 - 3 * N + 1) * e₁ - (N - 2) * e₂ - e₃

theorem vanish (hv : IsHalfHighest v) (hN : 6 ≤ N) (p : Pattern)
    (h : p.length = 6 ∧ ∃ x ∈ [0, 1, 3, 4], p[x]? = p[x + 1]?) : onPattern hN v p = 0 := by
  obtain ⟨hp, hx⟩ := h
  obtain ⟨a, b, c, d, e, f, rfl⟩ := exists_eq_six hp
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hx
  rcases hx with h | h | h | h <;> simp at h <;> subst h
  · exact hv.merged hN [] [c, d, e, f] a (by simp)
  · exact hv.merged hN [a] [d, e, f] b (by simp)
  · exact hv.merged hN [a, b, c] [f] d (by simp)
  · exact hv.merged hN [a, b, c, d] [] e (by simp)

theorem rotation_relation (hv : IsHalfHighest v) (hN : 6 ≤ N)
    (h : onPattern hN v [0, 1, 0, 2, 1, 2] - onPattern hN v [0, 1, 0, 2, 4, 2] -
        onPattern hN v [0, 1, 3, 2, 1, 2] + onPattern hN v [0, 1, 3, 2, 4, 2] =
      onPattern hN v [1, 0, 2, 1, 2, 0] - onPattern hN v [1, 0, 2, 1, 2, 3] -
        onPattern hN v [1, 0, 2, 4, 2, 0] + onPattern hN v [1, 0, 2, 4, 2, 3]) :
    (N - 3) * onPattern hN v [0, 1, 0, 0, 1, 0] + (N - 2) * onPattern hN v [0, 1, 2, 1, 2, 0] =
      (N - 2) * (N ^ 2 - 5 * N + 5) *
        (onPattern hN v [0, 1, 0, 2, 1, 2] - onPattern hN v [0, 1, 2, 0, 2, 1]) := by
  have a₁ := hv.fresh hN [0, 1, 0, 2] [2] [1, 0, 2] 4 (by decide)
  have a₂ := hv.fresh hN [0] [0, 2, 0, 2] [0, 2] 1 (by decide)
  have a₃ := hv.fresh hN [0, 1] [2, 1, 2] [0, 1, 2] 3 (by decide)
  have a₄ := hv.fresh hN [] [1, 2, 2, 1, 2] [1, 2] 0 (by decide)
  have a₅ := hv.fresh hN [0, 1] [2, 4, 2] [0, 1, 4, 2] 3 (by decide)
  have a₆ := hv.fresh hN [0, 1, 2, 2] [2] [0, 1, 2] 4 (by decide)
  have a₇ := hv.fresh hN [0] [2, 2, 0, 2] [0, 2] 1 (by decide)
  have a₈ := hv.fresh hN [] [1, 4, 2, 4, 2] [1, 4, 2] 0 (by decide)
  have a₉ := hv.fresh hN [4] [4, 2, 4, 2] [4, 2] 1 (by decide)
  have a₀ := hv.fresh hN [2] [4, 2, 4, 2] [4, 2] 1 (by decide)
  have b₁ := hv.fresh hN [1, 0, 2, 1, 2] [] [0, 1, 2] 3 (by decide)
  have b₂ := hv.fresh hN [1] [2, 1, 2, 1] [2, 1] 0 (by decide)
  have b₃ := hv.fresh hN [1, 0, 2] [2, 0] [1, 2, 0] 4 (by decide)
  have b₄ := hv.fresh hN [] [0, 2, 0, 2, 0] [2, 0] 1 (by decide)
  have b₅ := hv.fresh hN [1, 0, 2] [2, 3] [1, 0, 2, 3] 4 (by decide)
  have b₆ := hv.fresh hN [1, 0, 2, 0, 2] [] [1, 0, 2] 3 (by decide)
  have b₇ := hv.fresh hN [] [0, 2, 3, 2, 3] [0, 2, 3] 1 (by decide)
  have b₈ := hv.fresh hN [2] [2, 3, 2, 3] [2, 3] 0 (by decide)
  have b₉ := hv.fresh hN [3] [2, 3, 2, 3] [2, 3] 0 (by decide)
  have x₁ := hv.relabel hN [0, 2, 0, 2, 0, 2] [0, 1, 0, 1, 0, 1] (by decide)
  have x₂ := hv.relabel hN [4, 2, 4, 2, 4, 2] [0, 1, 0, 1, 0, 1] (by decide)
  have x₃ := hv.relabel hN [2, 0, 2, 0, 2, 0] [0, 1, 0, 1, 0, 1] (by decide)
  have x₄ := hv.relabel hN [2, 3, 2, 3, 2, 3] [0, 1, 0, 1, 0, 1] (by decide)
  have s₁ := hv.relabel hN [2, 1, 2, 2, 1, 2] [0, 1, 0, 0, 1, 0] (by decide)
  have z₁ := hv.relabel hN [1, 0, 2, 1, 2, 0] [0, 1, 2, 0, 2, 1] (by decide)
  have r₁ := hv.relabel hN [1, 0, 2, 0, 2, 1] [0, 1, 2, 1, 2, 0] (by decide)
  simp (disch := decide) only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, hv.vanish hN, x₁, x₂, x₃, x₄,
    s₁, z₁, r₁] at h a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉
  push_cast at *
  linear_combination -(N - 2) * (N - 3) * (N - 4) * h + (N - 2) * (N - 3) * a₅ -
    (N - 2) * (N - 3) * a₁ - (N - 2) * (N - 4) * a₃ - (N - 2) * a₆ - (N - 2) * a₈ + (N - 3) * a₂ +
    (N - 3) * a₄ + a₇ + a₉ + a₀ - (N - 2) * (N - 3) * b₅ + (N - 2) * (N - 3) * b₁ +
    (N - 2) * (N - 4) * b₃ + (N - 2) * b₆ + (N - 2) * b₇ - (N - 3) * b₂ - (N - 3) * b₄ - b₈ - b₉

end IsHalfHighest

theorem crossing_eq_of_rotate_eq {v h : Word N → ℂ} (hN : 6 ≤ N) (hq : IsNoncrossing 6 (v - h))
    (hinv : ∀ (σ : Equiv.Perm (Fin N)) I, I.length = 6 → h (I.map σ) = h I)
    (hrot : ∀ I, I.length = 6 → MagicUnitary.rotate h I = h I) :
    onPattern hN v [0, 1, 0, 2, 1, 2] - onPattern hN v [0, 1, 0, 2, 4, 2] -
        onPattern hN v [0, 1, 3, 2, 1, 2] + onPattern hN v [0, 1, 3, 2, 4, 2] =
      onPattern hN v [1, 0, 2, 1, 2, 0] - onPattern hN v [1, 0, 2, 1, 2, 3] -
        onPattern hN v [1, 0, 2, 4, 2, 0] + onPattern hN v [1, 0, 2, 4, 2, 3] := by
  have h₁ := crossing_eq_zero (a := label hN 0) (a' := label hN 3) (b := label hN 1)
    (b' := label hN 4) (τ := [.inr 0, .inr 1, .inr 2, .inl (label hN 2), .inr 3,
      .inl (label hN 2)]) hq rfl (by simp [label_inj]) (by simp [label_inj]) rfl
  have h₂ := crossing_eq_zero (a := label hN 1) (a' := label hN 4) (b := label hN 0)
    (b' := label hN 3) (τ := [.inr 0, .inr 1, .inl (label hN 2), .inr 2, .inl (label hN 2),
      .inr 3]) hq rfl (by simp [label_inj]) (by simp [label_inj]) rfl
  have hr : ∀ p : Pattern, p.length = 6 → onPattern hN h (p.rotate 1) = onPattern hN h p :=
    fun p hp => by
      rw [onPattern, List.map_rotate]
      exact hrot _ (by simpa using hp)
  have r₁ := hr [0, 1, 0, 2, 1, 2] rfl
  have r₂ := hr [0, 1, 0, 2, 4, 2] rfl
  have r₃ := hr [0, 1, 3, 2, 1, 2] rfl
  have r₄ := hr [0, 1, 3, 2, 4, 2] rfl
  have e₁ := onPattern_congr hinv hN le_rfl [1, 3, 2, 1, 2, 0] [1, 0, 2, 1, 2, 3] (by decide)
  have e₂ := onPattern_congr hinv hN le_rfl [1, 3, 2, 4, 2, 0] [1, 0, 2, 4, 2, 3] (by decide)
  simp [crossing, fill, onPattern] at h₁ h₂ r₁ r₂ r₃ r₄ e₁ e₂ ⊢
  linear_combination h₁ - h₂ - r₁ + r₂ + r₃ - r₄ - e₁ + e₂

abbrev GramTable := List (LetterCounts × CoefficientMatrix)

def GramTable.IsTableOf (T : GramTable) (m : ℕ) (p q : Pattern) : Prop :=
  (T.map Prod.fst).Nodup ∧ (∀ t ∈ extensions m 3, letterCounts p q t ∈ T.map Prod.fst) ∧
    ∀ e ∈ T, gramMatrix m p q e.1 = e.2

instance (T : GramTable) (m : ℕ) (p q : Pattern) : Decidable (T.IsTableOf m p q) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

noncomputable def GramTable.value (T : GramTable) (N m : ℕ) (ω ω' : Fin 5 → ℂ) : ℂ :=
  (T.map fun e => gramWeight N m e.1 * bilinear e.2 ω ω').sum

theorem gram_eq_table {w w' : Word N → ℂ} (hw : IsCyclicallyHighest 6 w)
    (hw' : IsCyclicallyHighest 6 w') (hN : 6 ≤ N) {m : ℕ} {p q : Pattern} {T : GramTable}
    (hp : m ≤ 3 ∧ p.length = 3 ∧ q.length = 3 ∧ (∀ i ∈ p, i < m) ∧ ∀ i ∈ q, i < m)
    (hT : T.IsTableOf m p q) : gram w w' (p.map (label hN)) (q.map (label hN)) =
      T.value N m (basicValues hN w) (basicValues hN w') := by
  obtain ⟨hm, hp, hq, hpm, hqm⟩ := hp
  obtain ⟨hnodup, hkeys, hT⟩ := hT
  rw [gram_eq hw hw' hN hm hp hq hpm hqm (T.map Prod.fst).toFinset fun t ht => by
    simpa using hkeys t ht, List.sum_toFinset _ hnodup, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun e he => by simp [hT e he])

def tableRepeated : GramTable := [
  ((2, 2, 2),
    ((1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((3, 3, 3),
    ((4, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 4, 4),
    ((7, 0, -1, 0, 0), (0, 0, 0, 0, 0), (-1, 0, 2, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((5, 5, 5),
    ((4, 0, -2, 0, 0), (0, 0, 0, 0, 0), (-2, 0, 1, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)))]

def tableDistinct : GramTable := [
  ((3, 3, 3),
    ((2, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1))),
  ((4, 4, 4),
    ((10, 0, 0, -1, -1), (0, 3, 0, 0, 0), (0, 0, 1, 0, 0), (-1, 0, 0, 3, 0), (-1, 0, 0, 0, 3))),
  ((5, 5, 5),
    ((20, 0, -2, -4, -4), (0, 3, 1, 1, 1), (-2, 1, 2, 0, 0), (-4, 1, 0, 3, 0), (-4, 1, 0, 0, 3))),
  ((6, 6, 6),
    ((16, -4, -4, -4, -4), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1)))]

def tableLeftSwap : GramTable := [
  ((3, 3, 3),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 1, 0, 0, 0))),
  ((4, 4, 4),
    ((1, -1, -1, -1, 0), (-1, 0, 0, 0, 3), (-1, 0, 0, 0, 0), (-1, 0, 0, 0, 0), (0, 3, 0, 0, 0))),
  ((5, 5, 5),
    ((8, -4, -4, -4, 0), (-4, 1, 0, 0, 3), (-4, 0, 1, 0, 1), (-4, 0, 0, 1, 1), (0, 3, 1, 1, 1))),
  ((6, 6, 6),
    ((16, -4, -4, -4, -4), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1)))]

def tableRightSwap : GramTable := [
  ((3, 3, 3),
    ((0, 0, 0, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 4, 4),
    ((1, -1, -1, 0, -1), (-1, 0, 0, 3, 0), (-1, 0, 0, 0, 0), (0, 3, 0, 0, 0), (-1, 0, 0, 0, 0))),
  ((5, 5, 5),
    ((8, -4, -4, 0, -4), (-4, 1, 0, 3, 0), (-4, 0, 1, 1, 0), (0, 3, 1, 1, 1), (-4, 0, 0, 1, 1))),
  ((6, 6, 6),
    ((16, -4, -4, -4, -4), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1)))]

def tableShared : GramTable := [
  ((3, 2, 2),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((3, 2, 3),
    ((-1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((3, 3, 2),
    ((-1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((3, 3, 3),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 3, 3),
    ((1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 3, 4),
    ((-3, 0, 1, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 4, 3),
    ((-3, 0, 0, 0, 0), (0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((4, 4, 4),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((5, 4, 4),
    ((3, 0, -1, 0, 0), (0, 0, 0, 0, 0), (-1, 0, 2, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((5, 4, 5),
    ((-4, 0, 2, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((5, 5, 4),
    ((-4, 0, 0, 0, 0), (0, 0, 0, 0, 0), (2, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0))),
  ((6, 5, 5),
    ((4, 0, -2, 0, 0), (0, 0, 0, 0, 0), (-2, 0, 1, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)))]

def tableRotated : GramTable := [
  ((3, 3, 3),
    ((0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0), (0, 0, 0, 1, 0))),
  ((4, 4, 4),
    ((1, -1, -1, -1, 0), (-1, 0, 0, 0, 0), (-1, 0, 0, 0, 0), (0, 0, 0, 0, 0), (-1, 0, 0, 3, 0))),
  ((5, 5, 5),
    ((8, -4, -4, -4, 0), (-4, 0, 0, 1, 1), (-4, 0, 1, 0, 1), (0, 1, 1, 0, 0), (-4, 1, 0, 3, 0))),
  ((6, 6, 6),
    ((16, -4, -4, -4, -4), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1), (-4, 1, 1, 1, 1)))]

theorem tableRepeated_isTableOf : tableRepeated.IsTableOf 2 [0, 1, 0] [0, 1, 0] := by
  decide +kernel

theorem tableDistinct_isTableOf : tableDistinct.IsTableOf 3 [0, 1, 2] [0, 1, 2] := by
  decide +kernel

theorem tableLeftSwap_isTableOf : tableLeftSwap.IsTableOf 3 [0, 1, 2] [1, 0, 2] := by
  decide +kernel

theorem tableRightSwap_isTableOf : tableRightSwap.IsTableOf 3 [0, 1, 2] [0, 2, 1] := by
  decide +kernel

theorem tableShared_isTableOf : tableShared.IsTableOf 3 [0, 1, 0] [2, 1, 2] := by
  decide +kernel

theorem tableRotated_isTableOf : tableRotated.IsTableOf 3 [0, 1, 2] [1, 2, 0] := by
  decide +kernel

def commonDenominator (N : ℕ) : ℂ := (N - 2) ^ 2 * (N - 3) * (N - 4) * (N - 5)

theorem factors_ne_zero (hN : 6 ≤ N) :
    (N : ℂ) - 2 ≠ 0 ∧ (N : ℂ) - 3 ≠ 0 ∧ (N : ℂ) - 4 ≠ 0 ∧ (N : ℂ) - 5 ≠ 0 := by
  have h : ∀ j < 6, (N : ℂ) - (j : ℕ) ≠ 0 := fun j hj =>
    sub_ne_zero.2 (by exact_mod_cast (show N ≠ j by omega))
  exact ⟨by simpa using h 2, by simpa using h 3, by simpa using h 4, by simpa using h 5⟩

section Values

variable (hN : 6 ≤ N)

include hN

theorem tableRepeated_value (X Y Z : ℂ) : commonDenominator N *
    tableRepeated.value N 2 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      N * (N ^ 4 - 12 * N ^ 3 + 50 * N ^ 2 - 85 * N + 50) * X ^ 2 +
        (N ^ 4 - 12 * N ^ 3 + 50 * N ^ 2 - 85 * N + 50) * Z ^ 2 -
        (2 * N ^ 3 - 18 * N ^ 2 + 48 * N - 40) * X * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableRepeated, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableDistinct_value (X Y Z : ℂ) : commonDenominator N *
    tableDistinct.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      (2 * N ^ 3 - 14 * N ^ 2 + 24 * N - 4) * X ^ 2 +
        (N ^ 3 - 9 * N ^ 2 + 23 * N - 14) * Y ^ 2 + (2 * N ^ 3 - 17 * N ^ 2 + 39 * N - 11) * Z ^ 2 -
        8 * X * Y - (4 * N ^ 2 - 16 * N + 4) * X * Z + (6 * N - 24) * Y * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableDistinct, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableLeftSwap_value (X Y Z : ℂ) : commonDenominator N *
    tableLeftSwap.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      (N ^ 2 - N - 4) * X ^ 2 + (N - 4) * Y ^ 2 + (7 * N - 26) * Z ^ 2 -
        (2 * N ^ 2 - 10 * N + 8) * X * Y - (4 * N ^ 2 - 20 * N + 24) * X * Z +
        (2 * N ^ 3 - 18 * N ^ 2 + 46 * N - 24) * Y * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableLeftSwap, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableRightSwap_value (X Y Z : ℂ) : commonDenominator N *
    tableRightSwap.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      (N ^ 2 - N - 4) * X ^ 2 + (N - 4) * Y ^ 2 + (7 * N - 26) * Z ^ 2 -
        (2 * N ^ 2 - 10 * N + 8) * X * Y - (4 * N ^ 2 - 20 * N + 24) * X * Z +
        (2 * N ^ 3 - 18 * N ^ 2 + 46 * N - 24) * Y * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableRightSwap, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableShared_value (X Y Z : ℂ) : commonDenominator N *
    tableShared.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      -(N ^ 4 - 10 * N ^ 3 + 30 * N ^ 2 - 25 * N) * X ^ 2 +
        (N ^ 4 - 13 * N ^ 3 + 58 * N ^ 2 - 99 * N + 45) * Z ^ 2 +
        (2 * N ^ 2 - 14 * N + 20) * X * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableShared, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableRotated_value (X Y Z : ℂ) : commonDenominator N *
    tableRotated.value N 3 ![X, Y, Z, Z, Z] ![X, Y, Z, Z, Z] =
      (N ^ 2 - N - 4) * X ^ 2 + Y ^ 2 + (N ^ 3 - 9 * N ^ 2 + 26 * N - 21) * Z ^ 2 -
        (2 * N ^ 2 - 10 * N + 8) * X * Y - (4 * N ^ 2 - 20 * N + 24) * X * Z +
        (4 * N - 14) * Y * Z := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableRotated, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableRepeated_value_of_sum_zero (P Q P' Q' : ℂ) : commonDenominator N *
    tableRepeated.value N 2 ![0, 0, P, Q, -(P + Q)] ![0, 0, P', Q', -(P' + Q')] =
      (N ^ 4 - 12 * N ^ 3 + 50 * N ^ 2 - 85 * N + 50) * (P * P') := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableRepeated, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableDistinct_value_of_sum_zero (P Q P' Q' : ℂ) : commonDenominator N *
    tableDistinct.value N 3 ![0, 0, P, Q, -(P + Q)] ![0, 0, P', Q', -(P' + Q')] =
      (N ^ 3 - 8 * N ^ 2 + 16 * N - 5) * (P * P') +
        (N ^ 3 - 9 * N ^ 2 + 23 * N - 15) * (P * Q' + Q * P' + 2 * (Q * Q')) := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableDistinct, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

theorem tableRightSwap_value_of_sum_zero (P Q P' Q' : ℂ) : commonDenominator N *
    tableRightSwap.value N 3 ![0, 0, P, Q, -(P + Q)] ![0, 0, P', Q', -(P' + Q')] =
      (N - 5) * (2 * (P * P') + P * Q' + Q * P') := by
  obtain ⟨h₂, h₃, h₄, h₅⟩ := factors_ne_zero hN
  simp [tableRightSwap, GramTable.value, gramWeight, freshCount, scale, commonDenominator,
    Finset.prod_Ico_succ_top, bilinear, combine]
  field_simp
  ring

end Values

end MaxQSub.General
