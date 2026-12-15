import MaxQSub.General.Exotic

namespace MaxQSub.General

open scoped InnerProductSpace

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem raise_prefix {E : Type*} [AddCommGroup E] {i : ℕ} (T : Word N → E) {I : Word N}
    (hi : i + 1 < 2 * I.length) (K : Word N) :
    raise i T (I ++ K) = raise i (fun J => T (J ++ K)) I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using single_prefix T (by omega) K
  · simpa using dup_prefix T (by omega) K

theorem lower_append_left {E : Type*} [AddCommGroup E] (i : ℕ) (T : Word N → E) (I K : Word N) :
    lower (2 * I.length + i) T (I ++ K) = lower i (fun J => T (I ++ J)) K := by
  induction I generalizing T with
  | nil => simp
  | cons a I ih =>
    have shift : ∀ J, lower (2 * (I.length + 1) + i) T (a :: J) =
        lower (2 * I.length + i) (fun L => T (a :: L)) J := fun J => by
      simp only [lower, show (2 * (I.length + 1) + i) % 2 = (2 * I.length + i) % 2 by omega,
        show (2 * (I.length + 1) + i) / 2 = (2 * I.length + i) / 2 + 1 by omega]
      split_ifs <;> rfl
    rw [List.length_cons, List.cons_append, shift, ih]
    rfl

theorem star_lower (i : ℕ) (z : Word N → ℂ) (I : Word N) :
    star (lower i z I) = lower i (fun J => star (z J)) I := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simp only [lower_even]
    induction x generalizing z I with
    | zero => simp
    | succ x ih => cases I <;> simp [ih]
  · simp only [lower_odd]
    induction x generalizing z I with
    | zero => cases I <;> simp
    | succ x ih => cases I <;> simp [ih]

theorem lower_smul_const (i : ℕ) (z : Word N → ℂ) (v : H) (I : Word N) :
    lower i (fun J => z J • v) I = lower i z I • v := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using (map_cap (LinearMap.toSpanSingleton ℂ H v) x z I).symm
  · simpa using (map_merge (LinearMap.toSpanSingleton ℂ H v) x z I).symm

theorem raise_smul_const (i : ℕ) (z : Word N → ℂ) (v : H) (I : Word N) :
    raise i (fun J => z J • v) I = raise i z I • v := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using (map_single (LinearMap.toSpanSingleton ℂ H v) x z I).symm
  · simpa using (map_dup (LinearMap.toSpanSingleton ℂ H v) x z I).symm

noncomputable def slice (s : ℕ) (u : Word N → ℂ) (a : Word N → H) : Word N → H := fun K =>
  ∑ L ∈ words N s, star (u (L ++ K)) • a L

section Slice

variable {s t k i : ℕ} {u : Word N → ℂ} {a b : Word N → H}

theorem inner_slice (v : H) (K : Word N) :
    ⟪v, slice s u a K⟫_ℂ = dot s (fun L => u (L ++ K) • v) a := by
  simp [slice, dot, inner_sum, inner_smul_left, inner_smul_right]

theorem lower_slice (j : ℕ) (K : Word N) :
    lower j (slice s u a) K = slice s (lower (2 * s + j) u) a K := by
  rw [show slice s u a = fun K => ∑ L ∈ words N s, star (u (L ++ K)) • a L from rfl, lower_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [lower_smul_const, ← mem_words.1 hL, lower_append_left, star_lower]

theorem isKilled_slice {q : ℕ}
    (h : ∀ j < q, ∀ I, I.length + 1 = s + t → lower (2 * s + j) u I = 0) :
    IsKilled q t (slice s u a) := by
  intro j hj K hK
  rw [lower_slice]
  exact Finset.sum_eq_zero fun L hL => by
    rw [h j hj _ (by simp [mem_words.1 hL]; omega), star_zero, zero_smul]

theorem slice_add (u' : Word N → ℂ) (K : Word N) :
    slice s (u + u') a K = slice s u a K + slice s u' a K := by
  simp [slice, add_smul, Finset.sum_add_distrib]

theorem slice_real_smul (β : ℝ) : slice s ((β : ℂ) • u) a = (β : ℂ) • slice s u a := by
  funext K
  simp [slice, Finset.smul_sum, smul_smul]

def gramForm (s : ℕ) (G : Kernel N) (a b : Word N → H) : ℂ :=
  ∑ L ∈ words N s, ∑ L' ∈ words N s, G L L' * ⟪a L, b L'⟫_ℂ

theorem dot_slice_slice {s' : ℕ} (u' : Word N → ℂ) :
    dot t (slice s u a) (slice s' u' b) = ∑ L ∈ words N s, ∑ L' ∈ words N s',
      (∑ K ∈ words N t, u (L ++ K) * star (u' (L' ++ K))) * ⟪a L, b L'⟫_ℂ := by
  simp only [dot, slice, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  simp
  ring

theorem mass_slice (u : Word N → ℂ) (a : Word N → H) :
    (mass t (slice s u a) : ℂ) = gramForm s (intervalGram t u) a a := by
  rw [← dot_self, dot_slice_slice]
  rfl

end Slice

noncomputable def eigenvalue (x : ℝ) (p : ℕ) : ℝ := if p % 2 = 0 then x else 1

structure IsList (x : ℝ) (U : ℕ → ℝ) (b : Word N → H) : Prop where
  side : ∀ p ≥ 1, ∀ i < 2 * p + 1, i ≠ p → ∀ y : Word N → H, IsKilled (2 * p - 1) p y →
    dot p y (lower i b) = 0
  middle : ∀ p ≥ 1, ∀ I, I.length = p → lower p b I = (eigenvalue x p : ℂ) • b I
  nonneg : ∀ s ≥ 1, 0 ≤ U s
  bound : ∀ s ≥ 1, ∀ c : Word N → H, IsKilled (2 * s - 1) s c →
    ‖dot s c b‖ ^ 2 ≤ mass s c * U s

section ListBounds

variable {s t k i p : ℕ} {u z : Word N → ℂ} {a b : Word N → H} {x : ℝ} {U : ℕ → ℝ}

theorem dot_reverse (n : ℕ) (c b : Word N → H) :
    dot n (fun I => c I.reverse) (fun I => b I.reverse) = dot n c b :=
  sum_words_reverse n fun I => ⟪c I, b I⟫_ℂ

omit [InnerProductSpace ℂ H] in
theorem IsKilled.reverse {c : Word N → H} (h : IsKilled (2 * s - 1) s c) :
    IsKilled (2 * s - 1) s fun I => c I.reverse := by
  intro i hi I hI
  have := lower_reverse (i := i) hi c (I := I.reverse) (by simpa using hI)
  rw [List.reverse_reverse] at this
  rw [← this]
  exact h _ (by omega) _ (by simpa using hI)

omit [InnerProductSpace ℂ H] in
theorem mass_reverse (n : ℕ) (c : Word N → H) : mass n (fun I => c I.reverse) = mass n c :=
  sum_words_reverse n fun I => ‖c I‖ ^ 2

theorem IsList.reverse (hb : IsList x U b) : IsList x U fun I => b I.reverse where
  side p hp i hi hne y hy := by
    rw [← hb.side p hp (2 * p - i) (by omega) (by omega) _ hy.reverse, ← dot_reverse]
    refine dot_congr (fun _ _ => rfl) fun I hI => ?_
    have := lower_reverse (m := p + 1) (i := i) (by omega) b (I := I) (by omega)
    rw [show 2 * (p + 1) - 2 - i = 2 * p - i by omega] at this
    exact this.symm
  middle p hp I hI := by
    have := lower_reverse (m := p + 1) (i := p) (by omega) b (I := I.reverse) (by simpa using hI)
    rw [show 2 * (p + 1) - 2 - p = p by omega, List.reverse_reverse] at this
    rw [← this, hb.middle p hp _ (by simpa using hI)]
  nonneg := hb.nonneg
  bound s hs c hc := by
    rw [← dot_reverse, ← mass_reverse]
    simpa using hb.bound s hs _ hc.reverse

theorem eigenvalue_sq (x : ℝ) (p : ℕ) : eigenvalue x p ^ 2 = if p % 2 = 0 then x ^ 2 else 1 := by
  unfold eigenvalue
  split_ifs <;> ring

theorem lowerBound_succ (hp : 1 ≤ p) (x : ℝ) (U : ℕ → ℝ) : lowerBound (N : ℝ) x U (p + 1) =
    eigenvalue x p ^ 2 * U p / returnFactor N p := by
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · rw [returnFactor_even (by omega), lowerBound, ite_eq_right (by simp), eigenvalue_sq]
    simp [show (2 * i + 1) / 2 = i by omega]
  · rw [returnFactor_odd, lowerBound, ite_eq_left (by simp [Nat.even_add]), eigenvalue_sq]
    simp [show (2 * i + 1 + 1) / 2 = i + 1 by omega, Nat.add_mod]

theorem lowerBound_nonneg (hN : 5 ≤ N) (hb : IsList x U b) (hp : 1 ≤ p) :
    0 ≤ lowerBound (N : ℝ) x U (p + 1) := by
  rw [lowerBound_succ hp]
  have := returnFactor_pos hN hp
  have := hb.nonneg p hp
  positivity

theorem IsList.dot_lowerPart (hN : 4 ≤ N) (hb : IsList x U b) (hp : 1 ≤ p) {T : Word N → H}
    (hT : IsKilled (2 * p - 1) p (lower p T)) : dot (p + 1) (lowerPart p T) b =
      ((returnFactor N p)⁻¹ * eigenvalue x p : ℝ) * dot p (lower p T) b := by
  rw [dot_lowerPart_of_side hN le_rfl fun i hi hne => hb.side p hp i hi hne _ hT,
    dot_congr (b' := (eigenvalue x p : ℂ) • b) (fun _ _ => rfl) fun I hI => hb.middle p hp I hI,
    dot_smul_right]
  push_cast
  ring

theorem IsList.norm_dot_lowerPart_le (hN : 5 ≤ N) (hb : IsList x U b) (hp : 1 ≤ p) {T : Word N → H}
    (hT : IsSplit p p T) : ‖dot (p + 1) (lowerPart p T) b‖ ^ 2 ≤
      mass (p + 1) (lowerPart p T) * lowerBound (N : ℝ) x U (p + 1) := by
  have hθ := returnFactor_pos hN hp
  rw [hb.dot_lowerPart (by omega) hp hT.middle, mass_lowerPart hN hp le_rfl hT, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, lowerBound_succ hp]
  calc ((returnFactor N p)⁻¹ * eigenvalue x p) ^ 2 * ‖dot p (lower p T) b‖ ^ 2
      ≤ ((returnFactor N p)⁻¹ * eigenvalue x p) ^ 2 *
          (mass p (lower p T) * U p) := by
        gcongr
        exact hb.bound p hp _ hT.middle
    _ = _ := by field_simp

theorem slice_lowerPart (hN : 4 ≤ N) (ha : IsList x U a) (hp : 1 ≤ p) {K : Word N} (hK : K.length = t)
    (hz : ∀ i < 2 * p - 1, ∀ I, I.length = p + t - 1 → lower i (lower p z) I = 0) :
    slice (p + 1) (lowerPart p z) a K =
      (((returnFactor N p)⁻¹ * eigenvalue x p : ℝ) : ℂ) • slice p (lower p z) a K := by
  refine ext_inner_left ℂ fun v => ?_
  set T : Word N → H := fun L => z (L ++ K) • v with hT
  have hlower : ∀ i < 2 * p + 1, ∀ I, I.length = p → lower i T I = lower i z (I ++ K) • v :=
    fun i hi I hI => by rw [hT, lower_smul_const, lower_append_right _ (by omega)]
  have hpart : ∀ L, L.length = p + 1 → lowerPart p z (L ++ K) • v = lowerPart p T L := by
    intro L hL
    simp only [lowerPart, refill, Pi.smul_apply, Finset.sum_apply, smul_assoc, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [raise_prefix _ (by omega), ← raise_smul_const]
    congr 1
    exact raise_congr i (fun I hI => (hlower p (by omega) I hI).symm) hL
  have hkilled : IsKilled (2 * p - 1) p (lower p T) := by
    intro i hi I hI
    have := lower_congr (m := p - 1) (i := i) (by omega)
      (fun J hJ => hlower p (by omega) J (by omega)) (I := I) (by omega)
    rw [this, lower_smul_const, ← lower_append_right _ (by omega),
      hz i hi _ (by simp; omega), zero_smul]
  rw [inner_slice, dot_congr hpart fun _ _ => rfl, ha.dot_lowerPart hN hp hkilled,
    inner_smul_right, inner_slice]
  congr 1
  exact dot_congr (fun I hI => hlower p (by omega) I hI) fun _ _ => rfl

end ListBounds

section Projected

open Matrix

variable {s t : ℕ} {u : Word N → ℂ} {a : Word N → H} {x : ℝ} {U : ℕ → ℝ}

noncomputable def transform (A : LetterMatrix N s) (a : Word N → H) : Word N → H := fun L =>
  ∑ h : Fin s → Fin N, vec A (L ++ (List.ofFn h).reverse) • a (List.ofFn h)

noncomputable def matrixForm (A : LetterMatrix N s) (a : Word N → H) : ℂ :=
  ∑ g, ∑ h, A g h * ⟪a (List.ofFn g), a (List.ofFn h)⟫_ℂ

theorem dot_transform (A B : LetterMatrix N s) (a : Word N → H) :
    dot s (transform A a) (transform B a) = matrixForm (star A * B) a := by
  simp only [dot, sum_words_eq_sum_ofFn, transform, vec_ofFn, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, matrixForm, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun g _ => ?_
  simp [star_apply]
  ring

theorem dot_transform_left (A : LetterMatrix N s) (a : Word N → H) :
    dot s (transform A a) a = matrixForm (star A) a := by
  simp only [dot, sum_words_eq_sum_ofFn, transform, vec_ofFn, sum_inner, inner_smul_left,
    matrixForm]
  rw [Finset.sum_comm]
  simp [star_apply]

theorem isKilled_transform {A : LetterMatrix N s} {q : ℕ} (hq : q ≤ 2 * s - 1)
    (hA : ∀ i < q, generator N s i * A = 0) (a : Word N → H) : IsKilled q s (transform A a) := by
  intro i hi L hL
  rw [show transform A a = fun L => ∑ h : Fin s → Fin N,
    vec A (L ++ (List.ofFn h).reverse) • a (List.ofFn h) from rfl, lower_sum]
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [lower_smul_const, ← lower_append_right _ (by omega),
    lower_vec (by omega) (hA i hi) (by simp; omega), zero_smul]

noncomputable def project (s : ℕ) (a : Word N → H) : Word N → H :=
  transform (partialProjection N s (2 * s - 1)) a

theorem matrixForm_projection (hN : 4 ≤ N) (a : Word N → H) :
    matrixForm (partialProjection N s (2 * s - 1)) a = mass s (project s a) ∧
      dot s (project s a) a = mass s (project s a) := by
  have hstar : star (partialProjection N s (2 * s - 1)) = partialProjection N s (2 * s - 1) :=
    star_partialProjection _
  have hself : dot s (project s a) (project s a) = dot s (project s a) a := by
    rw [project, dot_transform, dot_transform_left, hstar, partialProjection_mul_self hN le_rfl]
  rw [← dot_self, hself, project, dot_transform_left, hstar]
  exact ⟨rfl, rfl⟩

theorem map_project {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (ℓ : H →ₗ[ℂ] H')
    (a : Word N → H) (L : Word N) : ℓ (project s a L) = project s (fun I => ℓ (a I)) L := by
  simp [project, transform, map_sum, map_smul]

theorem project_eq_zero_of_raise (hN : 4 ≤ N) {g : Word N → H} (r : ℕ → Word N → H)
    (hg : ∀ I, I.length = s + 1 → g I = ∑ t ∈ Finset.range (2 * s + 1), raise t (r t) I)
    {L : Word N} (hL : L.length = s + 1) : project (s + 1) g L = 0 := by
  have hkilled : IsKilled (2 * (s + 1) - 1) (s + 1) (project (s + 1) g) :=
    isKilled_transform le_rfl (fun i hi => generator_mul_partialProjection hN le_rfl hi) g
  have hdot : dot (s + 1) (project (s + 1) g) g = 0 := by
    rw [dot_congr (fun _ _ => rfl) hg, ← star_dot]
    have : (fun I => ∑ t ∈ Finset.range (2 * s + 1), raise t (r t) I) =
        ∑ t ∈ Finset.range (2 * s + 1), raise t (r t) := by
      funext I
      simp
    rw [this, dot_sum_left, Finset.sum_eq_zero, star_zero]
    intro t ht
    rw [dot_raise (by simpa using ht)]
    exact dot_eq_zero_right fun I hI => hkilled t (by simp at ht; omega) I (by omega)
  have hmass : mass (s + 1) (project (s + 1) g) = 0 := by
    have := (matrixForm_projection (s := s + 1) hN g).2
    rw [hdot] at this
    exact_mod_cast this.symm
  exact eq_zero_of_mass_eq_zero hmass hL

theorem mass_le_of_sq_le {m h : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h) (H : m ^ 2 ≤ m * h) : m ≤ h := by
  rcases hm.eq_or_lt with rfl | hpos
  · exact hh
  · rw [sq] at H
    exact le_of_mul_le_mul_left H hpos

theorem mass_smul_complex (β : ℂ) (c : Word N → H) : mass s (β • c) = ‖β‖ ^ 2 * mass s c := by
  simp only [mass, Pi.smul_apply, norm_smul, mul_pow, Finset.mul_sum]

theorem IsList.bessel {b : Word N → H} (hb : IsList x U b) (hs : 1 ≤ s) {c₀ c₁ : Word N → H}
    (h₀ : IsKilled (2 * s - 1) s c₀) (h₁ : IsKilled (2 * s - 1) s c₁) (horth : dot s c₀ c₁ = 0) :
    ‖dot s c₀ b‖ ^ 2 / mass s c₀ + ‖dot s c₁ b‖ ^ 2 / mass s c₁ ≤ U s := by
  set α₀ := dot s c₀ b
  set α₁ := dot s c₁ b
  set m₀ := mass s c₀
  set m₁ := mass s c₁
  set S := ‖α₀‖ ^ 2 / m₀ + ‖α₁‖ ^ 2 / m₁
  have hS : 0 ≤ S := add_nonneg (div_nonneg (sq_nonneg _) (mass_nonneg _ _))
    (div_nonneg (sq_nonneg _) (mass_nonneg _ _))
  set k := (α₀ * ((m₀⁻¹ : ℝ) : ℂ)) • c₀ + (α₁ * ((m₁⁻¹ : ℝ) : ℂ)) • c₁
  have hk : IsKilled (2 * s - 1) s k := fun i hi I hI => by
    rw [← lowerL_apply, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      lowerL_apply, lowerL_apply, h₀ i hi I hI, h₁ i hi I hI, smul_zero, smul_zero, add_zero]
  have hterm : ∀ (α : ℂ) (m : ℝ), star (α * ((m⁻¹ : ℝ) : ℂ)) * α = ((‖α‖ ^ 2 / m : ℝ) : ℂ) := by
    intro α m
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm, ← mul_assoc,
      Complex.mul_conj']
    push_cast
    ring
  have hdot : dot s k b = (S : ℂ) := by
    rw [dot_add_left, dot_smul_left, dot_smul_left, hterm, hterm]
    simp only [S]
    push_cast
    rfl
  have hmass : mass s k = S := by
    have horth' : dot s ((α₀ * ((m₀⁻¹ : ℝ) : ℂ)) • c₀) ((α₁ * ((m₁⁻¹ : ℝ) : ℂ)) • c₁) = 0 := by
      rw [dot_smul_left, dot_smul_right, horth, mul_zero, mul_zero]
    have hpiece : ∀ (α : ℂ) (m : ℝ), 0 ≤ m → ‖α * ((m⁻¹ : ℝ) : ℂ)‖ ^ 2 * m = ‖α‖ ^ 2 / m := by
      intro α m hm
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_nonneg hm, mul_pow]
      rcases hm.eq_or_lt with rfl | hm
      · simp
      · field_simp
    rw [mass_add horth', mass_smul_complex, mass_smul_complex, hpiece _ _ (mass_nonneg _ _),
      hpiece _ _ (mass_nonneg _ _)]
  have hbound := hb.bound s hs k hk
  rw [hdot, hmass, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbound
  exact mass_le_of_sq_le hS (hb.nonneg s hs) hbound

theorem mass_project_le_of_isList (hN : 4 ≤ N) (ha : IsList x U a) (hs : 1 ≤ s) :
    mass s (project s a) ≤ U s := by
  have hbound := ha.bound s hs _ (isKilled_transform le_rfl
    (fun i hi => generator_mul_partialProjection hN le_rfl hi) a)
  rw [← project, (matrixForm_projection hN a).2, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hbound
  exact mass_le_of_sq_le (mass_nonneg _ _) (ha.nonneg s hs) hbound

theorem mass_project_le (hN : 4 ≤ N) (a : Word N → H) : mass s (project s a) ≤ mass s a := by
  have hbound := norm_dot_le s (project s a) a
  rw [(matrixForm_projection hN a).2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbound
  exact mass_le_of_sq_le (mass_nonneg _ _) (mass_nonneg _ _) hbound

theorem slice_project (hN : 4 ≤ N) (hu : IsKilled (2 * s - 1) (s + t) u) (a : Word N → H)
    {K : Word N} (hK : K.length = t) : slice s u (project s a) K = slice s u a K := by
  set P := partialProjection N s (2 * s - 1) with hP
  have hstar : ∀ g h, star (P g h) = P h g := fun g h =>
    congrFun (congrFun (star_partialProjection (N := N) (r := s) (2 * s - 1)) h) g
  have hfix := (isHighest_iff (r := s) hN fun L => u (L ++ K)).1 ((isHighest_iff_lower _).2
    fun i hi I hI => by
      rw [← lower_append_right _ (by omega)]
      exact hu i hi _ (by simp; omega))
  simp only [slice, sum_words_eq_sum_ofFn, project, transform, vec_ofFn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_smul, ← congrFun hfix h, mulVec, dotProduct, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [star_mul', hstar, mul_comm]

theorem mass_slice_le (hN : 4 ≤ N) (ha : IsList x U a) (hs : 1 ≤ s)
    (hfree : IsNoncrossing (2 * s) (gramVector s t u)) (hu : IsKilled (2 * s - 1) (s + t) u) :
    mass t (slice s u a) ≤
      mass (s + t) u * (U s / dimension (N : ℝ) s) := by
  have hform := (matrixForm_projection (s := s) hN a).1
  have hm := mass_project_le_of_isList hN ha hs
  set m := mass s (project s a)
  have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) s
  have key : (mass t (slice s u a) : ℂ) = (mass (s + t) u / dimension (N : ℝ) s * m : ℝ) := by
    rw [mass_slice, gramForm, sum_words_eq_sum_ofFn]
    simp only [sum_words_eq_sum_ofFn]
    have hG : ∀ g h : Fin s → Fin N, intervalGram t u (List.ofFn g) (List.ofFn h) =
        ((mass (s + t) u / dimension (N : ℝ) s : ℝ) : ℂ) * partialProjection N s (2 * s - 1) g h :=
      fun g h => congrFun (congrFun (intervalGram_eq hN hfree hu) g) h
    rw [Complex.ofReal_mul, ← hform, matrixForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [hG, mul_assoc]
  have key' : mass t (slice s u a) = mass (s + t) u / dimension (N : ℝ) s * m := by
    exact_mod_cast key
  have := mass_nonneg (s + t) u
  rw [key', div_mul_eq_mul_div, ← mul_div_assoc]
  gcongr

end Projected

section Cross

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {k p s t i : ℕ} {y u z : Word N → ℂ}

theorem MagicUnitary.IsFixed.raise (hi : i < 2 * k + 1) (h : M.IsFixed k y) :
    M.IsFixed (k + 1) (General.raise i y) := by
  obtain ⟨x, rfl | rfl⟩ := i.even_or_odd'
  · simpa using h.single (by omega)
  · simpa using h.dup (by omega)

theorem MagicUnitary.IsFixed.lowerPart (hpk : p ≤ k) (h : M.IsFixed k (lower p z)) :
    M.IsFixed (k + 1) (General.lowerPart p z) := by
  refine MagicUnitary.IsFixed.smul _ ?_
  rw [refill]
  refine Finset.sum_induction _ (M.IsFixed (k + 1)) (fun _ _ h h' => h.add h')
    (fun I _ => by simp) fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact (h.raise (by omega)).smul _

noncomputable def crossVector (p t : ℕ) (y u : Word N → ℂ) : Word N → ℂ :=
  turnback p t (MagicUnitary.tensor (p + t) y (MagicUnitary.conjReverse u))

theorem crossVector_append {I : Word N} (hI : I.length = p) (J : Word N) :
    crossVector p t y u (I ++ J) = ∑ K ∈ words N t, y (I ++ K) * star (u (J.reverse ++ K)) := by
  have := turnback_append t (MagicUnitary.tensor (p + t) y (MagicUnitary.conjReverse u)) I J
  rw [hI] at this
  rw [crossVector, this]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hlen : (I ++ K).length = p + t := by simp [hI, mem_words.1 hK]
  rw [MagicUnitary.tensor, List.take_left' hlen, List.drop_left' hlen]
  simp [MagicUnitary.conjReverse]

theorem MagicUnitary.IsFixed.crossVector (hy : M.IsFixed (p + t) y) (hu : M.IsFixed (s + t) u) :
    M.IsFixed (p + s) (General.crossVector p t y u) := by
  refine MagicUnitary.IsFixed.turnback ?_
  have := hy.tensor hu.conjReverse
  rwa [show p + t + (s + t) = p + 2 * t + s by ring] at this

theorem lower_crossVector_left (hy : IsKilled (2 * p - 1) (p + t) y) (hi : i < 2 * p - 1)
    {I : Word N} (hI : I.length + 1 = p + s) : lower i (crossVector p t y u) I = 0 := by
  obtain ⟨P, Q, rfl, hP⟩ : ∃ P Q : Word N, I = P ++ Q ∧ P.length + 1 = p :=
    ⟨I.take (p - 1), I.drop (p - 1), by simp, by simp; omega⟩
  have hsum : ∀ J, J.length = p → crossVector p t y u (J ++ Q) =
      ∑ K ∈ words N t, star (u (Q.reverse ++ K)) • y (J ++ K) := fun J hJ => by
    rw [crossVector_append hJ]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [lower_append_right _ (by omega), lower_congr (m := p - 1) (by omega)
    (fun J hJ => hsum J (by omega)) (by omega), lower_sum]
  refine Finset.sum_eq_zero fun K hK => ?_
  rw [lower_smul, ← lower_append_right _ (by omega),
    hy i hi _ (by simp [mem_words.1 hK]; omega), smul_zero]

theorem lower_crossVector_right (hu : IsKilled (2 * s - 1) (s + t) u) (hi : i < 2 * s - 1)
    {I : Word N} (hI : I.length + 1 = p + s) :
    lower (2 * p + i) (crossVector p t y u) I = 0 := by
  obtain ⟨P, Q, rfl, rfl⟩ : ∃ P Q : Word N, I = P ++ Q ∧ P.length = p :=
    ⟨I.take p, I.drop p, by simp, by simp; omega⟩
  have hsum : (fun J => crossVector P.length t y u (P ++ J)) =
      fun J => ∑ K ∈ words N t, y (P ++ K) • star (u (J.reverse ++ K)) :=
    funext fun J => crossVector_append rfl J
  rw [lower_append_left, hsum, lower_sum]
  refine Finset.sum_eq_zero fun K hK => ?_
  simp only [List.length_append] at hI
  have hrev := lower_reverse (i := i) hi (fun J => u (J ++ K)) (I := Q.reverse) (by simp; omega)
  rw [List.reverse_reverse] at hrev
  rw [lower_smul, ← star_lower i fun J => u (J.reverse ++ K), ← hrev,
    ← lower_append_right _ (by simp; omega),
    hu _ (by omega) _ (by simp [mem_words.1 hK]; omega), star_zero, smul_zero]

theorem crossVector_eq_zero (hfree : IsNoncrossing (p + s) (crossVector p t y u)) (hp : 1 ≤ p)
    (hps : p ≠ s) (hy : IsKilled (2 * p - 1) (p + t) y) (hu : IsKilled (2 * s - 1) (s + t) u)
    {I : Word N} (hI : I.length = p + s) : crossVector p t y u I = 0 := by
  refine eq_zero_of_mass_eq_zero (n := p + s) ?_ hI
  have := hfree.pair_eq_zero_of_cut (by omega) (2 * p - 1) (by omega)
    (fun I => star (crossVector p t y u I)) fun i hi hne I hI => by
      rw [← star_lower]
      rcases Nat.lt_or_ge i (2 * p - 1) with h | h
      · rw [lower_crossVector_left hy h hI, star_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * p + j := ⟨i - 2 * p, by omega⟩
        rw [lower_crossVector_right hu (by omega) hI, star_zero]
  rw [pair_star_self] at this
  exact_mod_cast this

theorem dot_slice_eq_zero (hfree : IsNoncrossing (p + s) (crossVector p t y u)) (hp : 1 ≤ p)
    (hps : p ≠ s) (hy : IsKilled (2 * p - 1) (p + t) y) (hu : IsKilled (2 * s - 1) (s + t) u)
    (a b : Word N → H) : dot t (slice p y a) (slice s u b) = 0 := by
  rw [dot_slice_slice]
  refine Finset.sum_eq_zero fun L hL => Finset.sum_eq_zero fun L' hL' => ?_
  have := crossVector_append (y := y) (u := u) (t := t) (mem_words.1 hL) L'.reverse
  rw [List.reverse_reverse] at this
  rw [← this, crossVector_eq_zero hfree hp hps hy hu (by simp [mem_words.1 hL, mem_words.1 hL']),
    zero_mul]

end Cross

theorem sq_add_le_of_mul {α β σ τ P Q : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hα : α ^ 2 ≤ τ * P) (hβ : β ^ 2 ≤ σ * Q) : (α + β) ^ 2 ≤ (τ + σ) * (P + Q) := by
  have hcross : 2 * (α * β) ≤ τ * Q + σ * P := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul hα hβ (by positivity) (by positivity)
    nlinarith [sq_nonneg (τ * Q - σ * P)]
  nlinarith

theorem sq_add_le_of_split {α β m₀ m₁ m₂ μ ν a b h r : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (h₁ : α ^ 2 ≤ (m₀ + m₁) * h) (h₂ : β ^ 2 ≤ m₂ * r) (hm : m₀ ≤ μ * a)
    (hm' : m₂ + m₁ ≤ ν * b) : (α + β) ^ 2 ≤ (μ + ν) * (max a b * h + b * r) := by
  obtain ⟨σ, hσ, hτ, hm₂', hσν⟩ : ∃ σ, 0 ≤ σ ∧ 0 ≤ μ + ν - σ ∧ m₂ = σ * b ∧ m₀ + m₁ ≤ (μ + ν - σ) * max a b := by
    rcases hb.eq_or_lt with rfl | hb
    · refine ⟨0, le_rfl, by linarith, by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left (le_max_left a 0) hμ
      have := mul_nonneg hν (le_max_right a 0)
      linarith
    · have hσ : m₁ ≤ (ν - m₂ / b) * b := by
        rw [sub_mul, div_mul_cancel₀ _ hb.ne']
        linarith
      have hν' : 0 ≤ ν - m₂ / b := nonneg_of_mul_nonneg_left (hm₁.trans hσ) hb
      refine ⟨m₂ / b, by positivity, by linarith, by field_simp, ?_⟩
      have := mul_le_mul_of_nonneg_left (le_max_left a b) hμ
      have := mul_le_mul_of_nonneg_left (le_max_right a b) hν'
      linarith
  have hM : 0 ≤ max a b := ha.trans (le_max_left a b)
  rw [show μ + ν = μ + ν - σ + σ by ring]
  refine sq_add_le_of_mul hσ hτ (mul_nonneg hM hh) (mul_nonneg hb hr) ?_ (by rwa [← mul_assoc, ← hm₂'])
  rw [← mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_right hσν hh)

theorem sq_add_add_le_of_bessel {α₀ α₁ β m₀ m₁ m₂ μ ν a b h r Z : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hb : 0 ≤ b) (hab : b ≤ a) (hZ : 0 ≤ Z) (hr : 0 ≤ r)
    (h₀ : α₀ ^ 2 ≤ m₀ * Z) (h₁ : α₁ ^ 2 ≤ m₁ * h) (h₂ : β ^ 2 ≤ m₂ * r)
    (hbessel : α₀ ^ 2 / m₀ + α₁ ^ 2 / m₁ ≤ h) (hm : m₀ ≤ μ * a) (hm' : m₂ + m₁ ≤ ν * b) :
    (α₀ + (α₁ + β)) ^ 2 ≤ (μ + ν) * ((a - b) * Z + b * (h + r)) := by
  have hX : ∀ {α m c : ℝ}, 0 ≤ m → α ^ 2 ≤ m * c → α ^ 2 ≤ m * (α ^ 2 / m) := fun {α m c} hm hα => by
    rcases hm.eq_or_lt with rfl | hm
    · simpa using hα
    · rw [mul_div_cancel₀ _ hm.ne']
  have hX₀ := hX hm₀ h₀
  have hX₁ := hX hm₁ h₁
  have hX₀Z : α₀ ^ 2 / m₀ ≤ Z := by
    rcases hm₀.eq_or_lt with rfl | hpos
    · simpa using hZ
    · rw [div_le_iff₀ hpos]
      linarith
  have hpart : α₀ ^ 2 ≤ μ * (a * (α₀ ^ 2 / m₀)) := by
    rw [← mul_assoc]
    exact hX₀.trans (mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg _) hm₀))
  have hrest : (α₁ + β) ^ 2 ≤ ν * (b * (α₁ ^ 2 / m₁) + b * r) := by
    rcases hb.eq_or_lt with rfl | hbpos
    · have hm₁0 : m₁ = 0 := by linarith
      have hm₂0 : m₂ = 0 := by linarith
      rw [hm₁0, zero_mul] at h₁
      rw [hm₂0, zero_mul] at h₂
      have e₁ : α₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))
      have e₂ : β = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₂ (sq_nonneg _))
      simp [e₁, e₂]
    · have hsum := sq_add_le_of_mul (α := α₁) (β := β) (τ := m₁ / b) (σ := m₂ / b)
        (P := b * (α₁ ^ 2 / m₁)) (Q := b * r) (div_nonneg hm₂ hbpos.le) (div_nonneg hm₁ hbpos.le)
        (mul_nonneg hbpos.le (div_nonneg (sq_nonneg _) hm₁)) (mul_nonneg hbpos.le hr)
        (by rw [show m₁ / b * (b * (α₁ ^ 2 / m₁)) = m₁ * (α₁ ^ 2 / m₁) by field_simp]; exact hX₁)
        (by rw [show m₂ / b * (b * r) = m₂ * r by field_simp]; exact h₂)
      refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      rw [← add_div, div_le_iff₀ hbpos]
      linarith
  have hall := sq_add_le_of_mul hν hμ (mul_nonneg (hb.trans hab) (div_nonneg (sq_nonneg _) hm₀))
    (add_nonneg (mul_nonneg hb (div_nonneg (sq_nonneg _) hm₁)) (mul_nonneg hb hr)) hpart hrest
  refine hall.trans (mul_le_mul_of_nonneg_left ?_ (add_nonneg hμ hν))
  nlinarith [mul_le_mul_of_nonneg_left hX₀Z (sub_nonneg.2 hab), mul_le_mul_of_nonneg_left hbessel hb]

structure MagicUnitary.IsTwoCut {A : Type*} [CStarAlgebra A] (M : MagicUnitary N A) (p q : ℕ)
    (z : Word N → ℂ) : Prop where
  exotic : M.IsExotic (p + 1 + q + 1) z
  first : ∀ i < 2 * p + 1, i ≠ p → ∀ I, I.length = p + 1 + q → lower i z I = 0
  second : ∀ j < 2 * q + 1, j ≠ q → ∀ I, I.length = p + 1 + q → lower (2 * (p + 1) + j) z I = 0

section TwoCut

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {p q i : ℕ} {z : Word N → ℂ}
  {a b : Word N → H} {x : ℝ} {U : ℕ → ℝ}

namespace MagicUnitary.IsTwoCut

theorem isExotic_lower (hz : M.IsTwoCut p q z) : M.IsExotic (p + 1 + q) (lower p z) :=
  hz.exotic.lower (by omega)

theorem isSplit (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q)) :
    IsSplit p (p + 1 + q) z :=
  ⟨hz.first, fun i hi I hI => hz.isExotic_lower.isKilled hlow i (by omega) I hI⟩

theorem lower_lowerPart (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q)) {j : ℕ}
    (hj : j < 2 * q + 1) {I : Word N} (hI : I.length = p + 1 + q) :
    lower (2 * (p + 1) + j) (lowerPart p z) I = 0 := by
  rw [← lowerL_apply, lowerPart, refill, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_eq_zero, smul_zero]
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_smul, lowerL_apply, Pi.smul_apply, show 2 * (p + 1) + j = 2 * p + j + 2 by ring,
    lower_raise_of_ge _ (by omega), raise_eq_zero (n := p + q) _ _ (fun J hJ =>
      hz.isExotic_lower.isKilled hlow (2 * p + j) (by omega) J (by omega)) (by omega), smul_zero]

theorem lower_upperPart (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q)) {j : ℕ}
    (hj : j < 2 * q + 1) {I : Word N} (hI : I.length = p + 1 + q) :
    lower (2 * (p + 1) + j) (upperPart p z) I = lower (2 * (p + 1) + j) z I := by
  rw [← lowerL_apply, upperPart, map_sub, Pi.sub_apply, lowerL_apply, lowerL_apply,
    hz.lower_lowerPart hlow hj hI, sub_zero]

theorem isFixed_lowerPart (hz : M.IsTwoCut p q z) : M.IsFixed (p + 1 + q + 1) (lowerPart p z) :=
  hz.isExotic_lower.fixed.lowerPart (by omega)

theorem isFixed_upperPart (hz : M.IsTwoCut p q z) : M.IsFixed (p + 1 + q + 1) (upperPart p z) :=
  hz.exotic.fixed.sub hz.isFixed_lowerPart

theorem slice_eq_add (z : Word N → ℂ) (p : ℕ) (a : Word N → H) : slice (p + 1) z a =
    slice (p + 1) (lowerPart p z) a + slice (p + 1) (upperPart p z) a := by
  funext K
  rw [Pi.add_apply, ← slice_add, upperPart, add_sub_cancel]

theorem slice_lowerPart (hN : 4 ≤ N) (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q))
    (ha : IsList x U a) (hp : 1 ≤ p) {K : Word N} (hK : K.length = q + 1) :
    slice (p + 1) (lowerPart p z) a K =
      ((((returnFactor N p)⁻¹ * eigenvalue x p : ℝ) : ℂ) • slice p (lower p z) a) K :=
  General.slice_lowerPart hN ha hp hK fun i hi I hI =>
    hz.isExotic_lower.isKilled hlow i (by omega) I (by omega)

theorem isKilled_slice_lower (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q))
    (a : Word N → H) : IsKilled (2 * (q + 1) - 1) (q + 1) (slice p (lower p z) a) :=
  isKilled_slice fun j hj I hI =>
    hz.isExotic_lower.isKilled hlow (2 * p + j) (by omega) I (by omega)

theorem dot_slice_lowerPart (hN : 4 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (ha : IsList x U a) (hp : 1 ≤ p) (c : Word N → H) :
    dot (q + 1) (slice (p + 1) (lowerPart p z) a) c =
      ((returnFactor N p)⁻¹ * eigenvalue x p : ℝ) * dot (q + 1) (slice p (lower p z) a) c := by
  rw [dot_congr (fun K hK => hz.slice_lowerPart hN hlow ha hp hK) fun _ _ => rfl, dot_smul_left]
  simp

theorem mass_slice_lowerPart_le (hN : 5 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (ha : IsList x U a) (hp : 1 ≤ p) (hpq : p ≤ q) :
    mass (q + 1) (slice (p + 1) (lowerPart p z) a) ≤ mass (p + 1 + q + 1) (lowerPart p z) *
      (lowerBound (N : ℝ) x U (p + 1) / dimension (N : ℝ) p) := by
  have hθ := returnFactor_pos hN hp
  have hy := hz.isExotic_lower
  have hfix : M.IsFixed (p + (q + 1)) (lower p z) := by
    convert hy.fixed using 1
    ring
  have hslice := mass_slice_le (t := q + 1) (by omega) ha hp
    (hlow _ (by omega) _ hfix.gramVector) fun i hi I hI => hy.isKilled hlow i (by omega) I (by omega)
  have hscale : mass (q + 1) (slice (p + 1) (lowerPart p z) a) =
      ((returnFactor N p)⁻¹ * eigenvalue x p) ^ 2 * mass (q + 1) (slice p (lower p z) a) := by
    rw [mass, mass, Finset.mul_sum]
    refine Finset.sum_congr rfl fun K hK => ?_
    rw [hz.slice_lowerPart (by omega) hlow ha hp (mem_words.1 hK), Pi.smul_apply, norm_smul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hscale, mass_lowerPart hN hp (by omega) (hz.isSplit hlow), lowerBound_succ hp]
  rw [show p + (q + 1) = p + 1 + q by ring] at hslice
  calc _ ≤ ((returnFactor N p)⁻¹ * eigenvalue x p) ^ 2 *
        (mass (p + 1 + q) (lower p z) * (U p / dimension (N : ℝ) p)) := by gcongr
    _ = _ := by field_simp

theorem mass_slice_upperPart_le (hN : 5 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (ha : IsList x U a) (hp : 1 ≤ p) (hpq : p + 1 < q) :
    mass (q + 1) (slice (p + 1) (upperPart p z) a) ≤ mass (p + 1 + q + 1) (upperPart p z) *
      (U (p + 1) / dimension (N : ℝ) (p + 1)) := by
  have hfix : M.IsFixed (p + 1 + (q + 1)) (upperPart p z) := hz.isFixed_upperPart
  exact mass_slice_le (t := q + 1) (by omega) ha (by omega) (hlow _ (by omega) _ hfix.gramVector)
    fun i hi I hI => isKilled_upperPart hN hp (by omega) (hz.isSplit hlow) i (by omega) I hI

theorem dot_slice_parts (hN : 5 ≤ N) (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q))
    (ha : IsList x U a) (hp : 1 ≤ p) (hpq : p < q) :
    dot (q + 1) (slice (p + 1) (lowerPart p z) a) (slice (p + 1) (upperPart p z) a) = 0 := by
  have hfix : M.IsFixed (p + 1 + (q + 1)) (upperPart p z) := hz.isFixed_upperPart
  have hy : M.IsFixed (p + (q + 1)) (lower p z) := by
    convert hz.isExotic_lower.fixed using 1
    ring
  rw [hz.dot_slice_lowerPart (by omega) hlow ha hp, dot_slice_eq_zero
    (hlow _ (by omega) _ (hy.crossVector hfix)) hp (by omega)
    (fun i hi I hI => hz.isExotic_lower.isKilled hlow i (by omega) I (by omega))
    fun i hi I hI => isKilled_upperPart hN hp (by omega) (hz.isSplit hlow) i (by omega) I hI,
    mul_zero]

theorem isSplit_slice (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q))
    (a : Word N → H) : IsSplit q q (slice (p + 1) (upperPart p z) a) where
  side j hj hne K hK := by
    rw [lower_slice]
    refine Finset.sum_eq_zero fun L hL => ?_
    have hlen : (L ++ K).length = p + 1 + q := by simp [mem_words.1 hL, hK]
    rw [hz.lower_upperPart hlow hj hlen, hz.second j hj hne _ hlen, star_zero, zero_smul]
  middle i hi K hK := by
    have hmiddle : ∀ J : Word N, J.length = q → lower q (slice (p + 1) (upperPart p z) a) J =
        slice (p + 1) (lower (2 * (p + 1) + q) z) a J := fun J hJ => by
      rw [lower_slice]
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [hz.lower_upperPart hlow (by omega) (by simp [mem_words.1 hL, hJ])]
    rw [lower_congr (m := q - 1) (by omega) (fun J hJ => hmiddle J (by omega)) (by omega)]
    exact isKilled_slice (t := q) (fun j hj I hI => (hz.exotic.lower (by omega)).isKilled hlow _
      (by omega) I hI) i hi K hK

theorem norm_dot_le (hN : 5 ≤ N) (hz : M.IsTwoCut p q z) (hlow : M.IsFreeBelow (p + 1 + q))
    (ha : IsList x U a) (hb : IsList x U b) (hp : 1 ≤ p) (hpq : p + 1 < q) :
    ‖dot (q + 1) (slice (p + 1) z a) b‖ ^ 2 ≤ mass (p + 1 + q + 1) z *
      (max (lowerBound (N : ℝ) x U (p + 1) / dimension (N : ℝ) p)
          (U (p + 1) / dimension (N : ℝ) (p + 1)) * U (q + 1) +
        U (p + 1) / dimension (N : ℝ) (p + 1) * lowerBound (N : ℝ) x U (q + 1)) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  set c₀ := slice (p + 1) (lowerPart p z) a with hc₀
  set c := slice (p + 1) (upperPart p z) a with hc
  have hsplit := hz.isSplit_slice hlow a
  have hkilled : IsKilled (2 * (q + 1) - 1) (q + 1) c₀ := by
    intro i hi K hK
    rw [lower_congr (m := q) (by omega) (fun J hJ => hz.slice_lowerPart (by omega) hlow ha hp hJ)
      (by omega), ← lowerL_apply, map_smul, lowerL_apply, Pi.smul_apply,
      hz.isKilled_slice_lower hlow a i hi K hK, smul_zero]
  have hkilled' := isKilled_upperPart hN (by omega) le_rfl hsplit
  have horth : dot (q + 1) c₀ (upperPart q c) = 0 := by
    have h₁ : dot (q + 1) (lowerPart q c) c₀ = 0 := by
      have hzero : ∀ i < 2 * q + 1, dot q (lower q c) (lower i c₀) = 0 := fun i hi =>
        dot_eq_zero_right fun I hI => hkilled i (by omega) I (by omega)
      rw [dot_lowerPart_of_side (by omega) le_rfl fun i hi _ => hzero i hi, hzero q (by omega),
        mul_zero]
    rw [upperPart, dot_sub_right, hz.dot_slice_parts hN hlow ha hp (by omega), ← star_dot, h₁,
      star_zero, sub_zero]
  have hdot : dot (q + 1) (slice (p + 1) z a) b =
      dot (q + 1) (c₀ + upperPart q c) b + dot (q + 1) (lowerPart q c) b := by
    rw [slice_eq_add, ← hc₀, ← hc, ← dot_add_left]
    congr 1
    rw [upperPart]
    abel
  have h₁ := hb.bound (q + 1) (by omega) (c₀ + upperPart q c) fun i hi I hI => by
    rw [← lowerL_apply, map_add, Pi.add_apply, lowerL_apply, lowerL_apply, hkilled i hi I hI,
      hkilled' i (by omega) I hI, add_zero]
  rw [mass_add horth] at h₁
  have h₂ := hb.norm_dot_lowerPart_le hN (by omega) hsplit
  have hm₀ := hz.mass_slice_lowerPart_le hN hlow ha hp (by omega)
  have hm := hz.mass_slice_upperPart_le hN hlow ha hp hpq
  rw [← hc, mass_eq_add hN (by omega) le_rfl hsplit] at hm
  rw [hdot, mass_eq_add hN hp (by omega) (hz.isSplit hlow)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (sq_add_le_of_split (mass_nonneg _ _) (mass_nonneg _ _) (mass_nonneg _ _) (mass_nonneg _ _)
      (div_nonneg (lowerBound_nonneg hN ha hp) (dimension_pos hN' _).le)
      (div_nonneg (ha.nonneg _ (by omega)) (dimension_pos hN' _).le) (hb.nonneg _ (by omega))
      (lowerBound_nonneg hN hb (by omega)) h₁ h₂ hm₀ hm)

theorem norm_dot_le_of_subspace (hN : 5 ≤ N) (hz : M.IsTwoCut p q z)
    (hlow : M.IsFreeBelow (p + 1 + q)) (ha : IsList x U a) (hb : IsList x U b) (hp : 1 ≤ p)
    (hpq : p + 1 < q) (S : Submodule ℂ H) (haS : ∀ L, L.length = p → project p a L ∈ S) {Z : ℝ}
    (hZ0 : 0 ≤ Z) (hZ : ∀ c, IsKilled (2 * (q + 1) - 1) (q + 1) c →
      (∀ K, K.length = q + 1 → c K ∈ S) → ‖dot (q + 1) c b‖ ^ 2 ≤ mass (q + 1) c * Z)
    (hab : U (p + 1) / dimension (N : ℝ) (p + 1) ≤
      lowerBound (N : ℝ) x U (p + 1) / dimension (N : ℝ) p) :
    ‖dot (q + 1) (slice (p + 1) z a) b‖ ^ 2 ≤ mass (p + 1 + q + 1) z *
      ((lowerBound (N : ℝ) x U (p + 1) / dimension (N : ℝ) p -
          U (p + 1) / dimension (N : ℝ) (p + 1)) * Z +
        U (p + 1) / dimension (N : ℝ) (p + 1) * (U (q + 1) + lowerBound (N : ℝ) x U (q + 1))) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  set c₀ := slice (p + 1) (lowerPart p z) a with hc₀
  set c := slice (p + 1) (upperPart p z) a with hc
  have hsplit := hz.isSplit_slice hlow a
  have hkilled : IsKilled (2 * (q + 1) - 1) (q + 1) c₀ := by
    intro i hi K hK
    rw [lower_congr (m := q) (by omega) (fun J hJ => hz.slice_lowerPart (by omega) hlow ha hp hJ)
      (by omega), ← lowerL_apply, map_smul, lowerL_apply, Pi.smul_apply,
      hz.isKilled_slice_lower hlow a i hi K hK, smul_zero]
  have hkilled' := isKilled_upperPart hN (by omega) le_rfl hsplit
  have horth : dot (q + 1) c₀ (upperPart q c) = 0 := by
    have h₁ : dot (q + 1) (lowerPart q c) c₀ = 0 := by
      have hzero : ∀ i < 2 * q + 1, dot q (lower q c) (lower i c₀) = 0 := fun i hi =>
        dot_eq_zero_right fun I hI => hkilled i (by omega) I (by omega)
      rw [dot_lowerPart_of_side (by omega) le_rfl fun i hi _ => hzero i hi, hzero q (by omega),
        mul_zero]
    rw [upperPart, dot_sub_right, hz.dot_slice_parts hN hlow ha hp (by omega), ← star_dot, h₁,
      star_zero, sub_zero]
  have hu : IsKilled (2 * p - 1) (p + (q + 1)) (lower p z) := fun i hi I hI =>
    hz.isExotic_lower.isKilled hlow i (by omega) I (by omega)
  have hmem : ∀ K, K.length = q + 1 → c₀ K ∈ S := fun K hK => by
    rw [hc₀, hz.slice_lowerPart (by omega) hlow ha hp hK, Pi.smul_apply,
      ← slice_project (by omega) hu a hK]
    exact S.smul_mem _ (S.sum_mem fun L hL => S.smul_mem _ (haS L (mem_words.1 hL)))
  have hdot : dot (q + 1) (slice (p + 1) z a) b =
      dot (q + 1) c₀ b + (dot (q + 1) (upperPart q c) b + dot (q + 1) (lowerPart q c) b) := by
    rw [slice_eq_add, ← hc₀, ← hc, ← dot_add_left, ← dot_add_left, ← add_assoc]
    congr 1
    rw [upperPart]
    abel
  have h₀ := hZ c₀ hkilled hmem
  have h₁ := hb.bound (q + 1) (by omega) _ hkilled'
  have h₂ := hb.norm_dot_lowerPart_le hN (by omega) hsplit
  have hbessel := hb.bessel (by omega) hkilled hkilled' horth
  have hm₀ := hz.mass_slice_lowerPart_le hN hlow ha hp (by omega)
  have hm := hz.mass_slice_upperPart_le hN hlow ha hp hpq
  rw [← hc, mass_eq_add hN (by omega) le_rfl hsplit] at hm
  rw [hdot, mass_eq_add hN hp (by omega) (hz.isSplit hlow)]
  have htri : ‖dot (q + 1) c₀ b + (dot (q + 1) (upperPart q c) b + dot (q + 1) (lowerPart q c) b)‖ ≤
      ‖dot (q + 1) c₀ b‖ + (‖dot (q + 1) (upperPart q c) b‖ + ‖dot (q + 1) (lowerPart q c) b‖) :=
    (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  exact sq_add_add_le_of_bessel (mass_nonneg (q + 1) c₀) (mass_nonneg (q + 1) (upperPart q c))
    (mass_nonneg (q + 1) (lowerPart q c)) (mass_nonneg (p + 1 + q + 1) (lowerPart p z))
    (mass_nonneg (p + 1 + q + 1) (upperPart p z))
    (div_nonneg (ha.nonneg _ (by omega)) (dimension_pos hN' _).le)
    hab hZ0 (lowerBound_nonneg hN hb (by omega)) h₀ h₁ h₂ hbessel hm₀ hm

end MagicUnitary.IsTwoCut

end TwoCut

section OperatorBound

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {m s t : ℕ} {u : Word N → ℂ}
  {a : Word N → H} {c κ : ℝ}

theorem mass_slice_le_mul (s t : ℕ) (u : Word N → ℂ) (a : Word N → H) :
    mass t (slice s u a) ≤ mass (s + t) u * mass s a := by
  rw [mass, mass, sum_words_add, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun K _ => ?_
  calc ‖slice s u a K‖ ^ 2 ≤ (∑ L ∈ words N s, ‖u (L ++ K)‖ * ‖a L‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun L _ => ?_)
        rw [norm_smul, norm_star]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

def MagicUnitary.HasRemainder (M : MagicUnitary N A) (m : ℕ) (κ : ℝ) : Prop :=
  ∀ y, M.IsExotic (2 * m) y → ∃ r, M.IsExotic (2 * m) r ∧
    mass (2 * m) r ≤ κ ^ 2 * mass (2 * m) y ^ 2 ∧ ∀ g h : Fin m → Fin N,
      intervalGram m y (List.ofFn g) (List.ofFn h) =
        ((mass (2 * m) y / dimension (N : ℝ) m : ℝ) : ℂ) * partialProjection N m (2 * m - 1) g h +
          r (List.ofFn g ++ (List.ofFn h).reverse)

variable (M H) in
structure IsOperatorBound (m : ℕ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  bound : ∀ y, M.IsExotic (2 * m) y → ∀ a : Word N → H,
    mass m (slice m y a) ≤ c ^ 2 * (mass (2 * m) y * mass m a)

theorem isOperatorBound_one : IsOperatorBound H M m 1 where
  nonneg := zero_le_one
  bound y _ a := by simpa [two_mul] using mass_slice_le_mul m m y a

theorem IsOperatorBound.mass_slice_le (hN : 4 ≤ N) (hc : IsOperatorBound H M m c)
    {y r : Word N → ℂ} (hr : M.IsExotic (2 * m) r) (hgram : ∀ g h : Fin m → Fin N,
      intervalGram m y (List.ofFn g) (List.ofFn h) =
        ((mass (2 * m) y / dimension (N : ℝ) m : ℝ) : ℂ) * partialProjection N m (2 * m - 1) g h +
          r (List.ofFn g ++ (List.ofFn h).reverse)) (a : Word N → H) :
    mass m (slice m y a) ≤
      (mass (2 * m) y / dimension (N : ℝ) m + c * √(mass (2 * m) r)) * mass m a := by
  have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) m
  have hc0 := hc.nonneg
  have hy0 := mass_nonneg (2 * m) y
  have ha0 := mass_nonneg m a
  have hr0 := mass_nonneg (2 * m) r
  have key : (mass m (slice m y a) : ℂ) = (mass (2 * m) y / dimension (N : ℝ) m *
      mass m (project m a) : ℝ) + dot m (slice m r a) fun K => a K.reverse := by
    have hsecond : dot m (slice m r a) (fun K => a K.reverse) =
        ∑ g : Fin m → Fin N, ∑ h : Fin m → Fin N, r (List.ofFn g ++ (List.ofFn h).reverse) *
          ⟪a (List.ofFn g), a (List.ofFn h)⟫_ℂ := by
      rw [dot, ← sum_words_reverse, sum_words_eq_sum_ofFn, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [slice, sum_inner, inner_smul_left, sum_words_eq_sum_ofFn]
    rw [mass_slice, gramForm, sum_words_eq_sum_ofFn, Complex.ofReal_mul,
      ← (matrixForm_projection hN a).1, matrixForm, hsecond, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sum_words_eq_sum_ofFn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by rw [hgram]; ring
  have hdot : ‖dot m (slice m r a) fun K => a K.reverse‖ ≤ c * √(mass (2 * m) r) * mass m a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ mass m (slice m r a) * mass m (fun K => a K.reverse) := norm_dot_le _ _ _
      _ ≤ c ^ 2 * (mass (2 * m) r * mass m a) * mass m a := by
          rw [mass_reverse]
          gcongr
          exact hc.bound r hr a
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hr0]; ring
  have hnorm := congrArg norm key
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _)] at hnorm
  rw [hnorm]
  refine (norm_add_le _ _).trans ?_
  have hp0 := mass_nonneg m (project m a)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc _ ≤ mass (2 * m) y / dimension (N : ℝ) m * mass m a + c * √(mass (2 * m) r) * mass m a := by
        gcongr
        exact mass_project_le hN a
    _ = _ := by ring

theorem IsOperatorBound.improve (hN : 4 ≤ N) (hκ : 0 ≤ κ) (hM : M.HasRemainder m κ)
    (hc : IsOperatorBound H M m c) :
    IsOperatorBound H M m (√(1 / dimension (N : ℝ) m + c * κ)) where
  nonneg := Real.sqrt_nonneg _
  bound y hy a := by
    obtain ⟨r, hr, hmass, hgram⟩ := hM y hy
    have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) m
    have hy0 := mass_nonneg (2 * m) y
    have hsqrt : √(mass (2 * m) r) ≤ κ * mass (2 * m) y := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hmass.trans_eq (by ring)
    rw [Real.sq_sqrt (by have := hc.nonneg; positivity)]
    refine (hc.mass_slice_le hN hr hgram a).trans ?_
    have := mul_le_mul_of_nonneg_left hsqrt hc.nonneg
    have := mass_nonneg m a
    calc _ ≤ (mass (2 * m) y / dimension (N : ℝ) m + c * (κ * mass (2 * m) y)) * mass m a := by
          gcongr
      _ = _ := by field_simp

variable (H M) in
noncomputable def operatorNorm (m : ℕ) : ℝ := sInf {c | IsOperatorBound H M m c}

theorem isOperatorBound_operatorNorm : IsOperatorBound H M m (operatorNorm H M m) := by
  set S := {c | IsOperatorBound H M m c}
  have hne : S.Nonempty := ⟨1, isOperatorBound_one⟩
  have h0 : 0 ≤ sInf S := le_csInf hne fun c hc => hc.nonneg
  refine ⟨h0, fun y hy a => ?_⟩
  have hm : 0 ≤ mass (2 * m) y * mass m a := mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)
  rcases hm.eq_or_lt with h | h
  · have := isOperatorBound_one.bound y hy a
    rw [← h] at this ⊢
    simpa using this
  · rw [← div_le_iff₀ h]
    refine (Real.sqrt_le_left h0).1 (le_csInf hne fun c hc => ?_)
    exact (Real.sqrt_le_left hc.nonneg).2 ((div_le_iff₀ h).2 (hc.bound y hy a))

theorem IsOperatorBound.operatorNorm_le (hc : IsOperatorBound H M m c) : operatorNorm H M m ≤ c :=
  csInf_le ⟨0, fun _ hc => hc.nonneg⟩ hc

theorem exists_lt_mass_slice {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ operatorNorm H M m) :
    ∃ (y : Word N → ℂ) (a : Word N → H), M.IsExotic (2 * m) y ∧
      (operatorNorm H M m - ε) ^ 2 * (mass (2 * m) y * mass m a) < mass m (slice m y a) := by
  by_contra h
  push Not at h
  have := IsOperatorBound.operatorNorm_le (H := H) (M := M) (m := m)
    ⟨by linarith, fun y hy a => h y a hy⟩
  linarith

theorem exists_isOperatorBound (hN : 4 ≤ N) (hκ : 0 ≤ κ) (hM : M.HasRemainder m κ) :
    IsOperatorBound H M m ((κ + √(κ ^ 2 + 4 / dimension (N : ℝ) m)) / 2) := by
  have hmem := isOperatorBound_operatorNorm (H := H) (M := M) (m := m)
  have h0 := hmem.nonneg
  have hd := dimension_pos (by exact_mod_cast hN : (4 : ℝ) ≤ N) m
  have hstep := (hmem.improve hN hκ hM).operatorNorm_le
  rw [Real.le_sqrt h0 (by positivity)] at hstep
  have hle : operatorNorm H M m ≤ (κ + √(κ ^ 2 + 4 / dimension (N : ℝ) m)) / 2 := by
    have : 2 * operatorNorm H M m - κ ≤ √(κ ^ 2 + 4 / dimension (N : ℝ) m) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : 4 / dimension (N : ℝ) m = 4 * (1 / dimension (N : ℝ) m) := by ring
      rw [this]
      nlinarith
    linarith
  refine ⟨h0.trans hle, fun y hy a => (hmem.bound y hy a).trans ?_⟩
  have := mul_nonneg (mass_nonneg (2 * m) y) (mass_nonneg m a)
  gcongr

end OperatorBound

section Even

variable {A : Type*} [CStarAlgebra A] {M : MagicUnitary N A} {p m : ℕ} {z : Word N → ℂ}
  {a b : Word N → H} {x : ℝ} {U : ℕ → ℝ}

def IsRecut (a b : Word N → H) : Prop := ∀ (s t : ℕ) (u : Word N → ℂ),
  dot t (slice (s + 2) (MagicUnitary.rotate u) a) b = dot (t + 2) (slice s u a) b

theorem IsList.norm_dot_le_of_isSplit (hN : 5 ≤ N) (hb : IsList x U b) (hp : 1 ≤ p)
    {c : Word N → H} (hc : IsSplit p p c) : ‖dot (p + 1) c b‖ ^ 2 ≤
      mass (p + 1) c * (U (p + 1) + lowerBound (N : ℝ) x U (p + 1)) := by
  have hupper := hb.bound (p + 1) (by omega) _ fun i hi I hI =>
    isKilled_upperPart hN hp le_rfl hc i (by omega) I hI
  have hlower := hb.norm_dot_lowerPart_le hN hp hc
  have hdot : dot (p + 1) c b = dot (p + 1) (upperPart p c) b + dot (p + 1) (lowerPart p c) b := by
    rw [← dot_add_left, upperPart, sub_add_cancel]
  rw [hdot, mass_eq_add hN hp le_rfl hc, add_comm (mass _ _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (sq_add_le_of_mul (mass_nonneg _ _) (mass_nonneg _ _) (hb.nonneg _ (by omega))
      (lowerBound_nonneg hN hb hp) hupper hlower)

theorem MagicUnitary.IsTwoCut.norm_dot_even_le_add (hN : 5 ≤ N) (hp : 1 ≤ p)
    (hz : M.IsTwoCut p (p + 3) z) (hlow : M.IsFreeBelow (2 * (p + 2)))
    (ha : IsList x U a) (hb : IsList x U b) (hab : IsRecut a b) {c Y : ℝ}
    (hc : IsOperatorBound H M (p + 2) c) (hY : 0 ≤ Y)
    (hbound : ∀ T : Word N → H, IsSplit (p + 3) (p + 3) T →
      ‖dot (p + 3 + 1) T b‖ ^ 2 ≤ mass (p + 3 + 1) T * Y) :
    ‖dot (p + 3 + 1) (slice (p + 1) z a) b‖ ≤
      √(mass (p + 1 + (p + 3) + 1) (lowerPart p z) *
        (eigenvalue x p ^ 2 / returnFactor N p * U (p + 2) ^ 2 * c ^ 2)) +
      √(mass (p + 1 + (p + 3) + 1) (upperPart p z) *
        (U (p + 1) * Y / dimension (N : ℝ) (p + 1))) := by
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  have hk : 2 * (p + 2) = p + 1 + (p + 3) := by ring
  rw [hk] at hlow
  have hθ := returnFactor_pos hN hp
  have hd := dimension_pos hN' (p + 1)
  have hH := ha.nonneg (p + 2) (by omega)
  have hs := ha.nonneg (p + 1) (by omega)
  have hc0 := hc.nonneg
  set y := rotate (lower p z) with hy
  have hexotic : M.IsExotic (2 * (p + 2)) y := by
    rw [hk]
    exact hz.isExotic_lower.rotate
  have hmass : mass (2 * (p + 2)) y = mass (p + 1 + (p + 3)) (lower p z) := by
    rw [hk]
    exact sum_words_rotate 1 fun I => ‖lower p z I‖ ^ 2
  have hkilled : IsKilled (2 * (2 * (p + 2)) - 1) (2 * (p + 2)) y :=
    hexotic.isKilled (by rwa [hk])
  have hlower : ‖dot (p + 3 + 1) (slice (p + 1) (lowerPart p z) a) b‖ ^ 2 ≤
      mass (p + 1 + (p + 3) + 1) (lowerPart p z) *
        (eigenvalue x p ^ 2 / returnFactor N p * U (p + 2) ^ 2 * c ^ 2) := by
    rw [hz.dot_slice_lowerPart (by omega) hlow ha hp, show p + 3 + 1 = p + 2 + 2 by ring, ← hab,
      ← hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      mass_lowerPart hN hp (by omega) (hz.isSplit hlow), ← hmass]
    have h₁ := hb.bound (p + 2) (by omega) (slice (p + 2) y a) (isKilled_slice fun j hj I hI =>
      hkilled _ (by omega) I (by omega))
    have h₂ : mass (p + 2) (slice (p + 2) y a) ≤
        c ^ 2 * (mass (2 * (p + 2)) y * U (p + 2)) := by
      have hproject : mass (p + 2) (slice (p + 2) y a) =
          mass (p + 2) (slice (p + 2) y (project (p + 2) a)) :=
        Finset.sum_congr rfl fun K hK => by
          rw [slice_project (t := p + 2) (by omega) (fun i hi I hI => hkilled i (by omega) I
            (by omega)) a (mem_words.1 hK)]
      rw [hproject]
      refine (hc.bound y hexotic _).trans ?_
      have := mass_nonneg (2 * (p + 2)) y
      gcongr
      exact mass_project_le_of_isList (by omega) ha (by omega)
    calc _ ≤ ((returnFactor N p)⁻¹ * eigenvalue x p) ^ 2 * (c ^ 2 * (mass (2 * (p + 2)) y *
          U (p + 2)) * U (p + 2)) := by
          gcongr
          exact h₁.trans (by gcongr)
      _ = _ := by field_simp
  have hupper : ‖dot (p + 3 + 1) (slice (p + 1) (upperPart p z) a) b‖ ^ 2 ≤
      mass (p + 1 + (p + 3) + 1) (upperPart p z) *
        (U (p + 1) * Y / dimension (N : ℝ) (p + 1)) := by
    refine (hbound _ (hz.isSplit_slice hlow a)).trans ?_
    have := hz.mass_slice_upperPart_le hN hlow ha hp (by omega)
    calc _ ≤ mass (p + 1 + (p + 3) + 1) (upperPart p z) *
          (U (p + 1) / dimension (N : ℝ) (p + 1)) * Y := by gcongr
      _ = _ := by ring
  rw [slice_eq_add, dot_add_left]
  exact (norm_add_le _ _).trans
    (add_le_add (Real.le_sqrt_of_sq_le hlower) (Real.le_sqrt_of_sq_le hupper))

theorem MagicUnitary.IsTwoCut.norm_dot_even_le (hN : 5 ≤ N) (hp : 1 ≤ p)
    (hz : M.IsTwoCut p (p + 3) z) (hlow : M.IsFreeBelow (2 * (p + 2)))
    (ha : IsList x U a) (hb : IsList x U b) (hab : IsRecut a b) {c Y : ℝ}
    (hc : IsOperatorBound H M (p + 2) c) (hY : 0 ≤ Y)
    (hbound : ∀ T : Word N → H, IsSplit (p + 3) (p + 3) T →
      ‖dot (p + 3 + 1) T b‖ ^ 2 ≤ mass (p + 3 + 1) T * Y) :
    ‖dot (p + 3 + 1) (slice (p + 1) z a) b‖ ^ 2 ≤ mass (p + 1 + (p + 3) + 1) z *
      (eigenvalue x p ^ 2 / returnFactor N p * U (p + 2) ^ 2 * c ^ 2 +
        U (p + 1) * Y / dimension (N : ℝ) (p + 1)) := by
  have hk : 2 * (p + 2) = p + 1 + (p + 3) := by ring
  have hθ := returnFactor_pos hN hp
  have hd := dimension_pos (by exact_mod_cast (by omega : 4 ≤ N) : (4 : ℝ) ≤ N) (p + 1)
  have hH := ha.nonneg (p + 2) (by omega)
  have hs := ha.nonneg (p + 1) (by omega)
  have hlow' := hlow
  rw [hk] at hlow'
  have hL := mass_nonneg (p + 1 + (p + 3) + 1) (lowerPart p z)
  have hU := mass_nonneg (p + 1 + (p + 3) + 1) (upperPart p z)
  rw [mass_eq_add hN hp (by omega) (hz.isSplit hlow')]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (hz.norm_dot_even_le_add hN hp hlow ha hb hab hc hY hbound) 2).trans
    (sq_add_le_of_mul hU hL (by positivity) (by positivity) ?_ ?_)
  · rw [Real.sq_sqrt (by positivity)]
  · rw [Real.sq_sqrt (by positivity)]

end Even

end MaxQSub.General
