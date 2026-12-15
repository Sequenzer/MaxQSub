import MaxQSub.General.Spectral

namespace MaxQSub.General

open scoped ComplexOrder InnerProductSpace

variable {N : ℕ} {A : Type} [CStarAlgebra A]

namespace MagicUnitary

variable {M : MagicUnitary N A}

theorem sum_coeff_eq_one (S : Word N) : ∑ T ∈ words N S.length, M.coeff S T = 1 := by
  induction S with
  | nil => simp [sum_words_zero, coeff]
  | cons s S ih =>
    simp only [List.length_cons, sum_words_succ, coeff, ← Finset.mul_sum, ih, mul_one, M.row]

theorem IsFixed.sum_star_smul_coeff {k : ℕ} {ξ : Word N → ℂ} (hξ : M.IsFixed k ξ) {J : Word N}
    (hJ : J.length = k) : ∑ I ∈ words N k, star (ξ I) • M.coeff I J = star (ξ J) • (1 : A) := by
  set y : Word N → A := fun J => ∑ I ∈ words N k, ξ I • star (M.coeff I J)
  set S : ℂ := ∑ I ∈ words N k, star (ξ I) * ξ I
  have hstar : ∀ J, star (y J) = ∑ I ∈ words N k, star (ξ I) • M.coeff I J := fun J => by
    simp [y, star_sum, star_smul]
  have hyy : ∑ J ∈ words N k, star (y J) * y J = S • 1 := by
    calc ∑ J ∈ words N k, star (y J) * y J
        = ∑ I ∈ words N k, ∑ I' ∈ words N k,
            (star (ξ I') * ξ I) • ∑ J ∈ words N k, M.coeff I' J * star (M.coeff I J) := by
          simp only [hstar, y, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, Finset.smul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
      _ = ∑ I ∈ words N k, (star (ξ I) * ξ I) • (1 : A) := by
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [Finset.sum_congr rfl fun I' hI' => by
            rw [M.sum_coeff_mul_star_coeff_right (mem_words.1 hI') (mem_words.1 hI)]]
          simp [hI]
      _ = S • 1 := Finset.sum_smul.symm
  have hy : ∑ J ∈ words N k, star (ξ J) • y J = S • 1 := by
    calc ∑ J ∈ words N k, star (ξ J) • y J
        = ∑ I ∈ words N k, ξ I • star (∑ J ∈ words N k, ξ J • M.coeff I J) := by
          simp only [y, Finset.smul_sum, smul_smul, star_sum, star_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by rw [mul_comm]
      _ = ∑ I ∈ words N k, ξ I • star (ξ I • (1 : A)) :=
          Finset.sum_congr rfl fun I hI => by rw [hξ I (mem_words.1 hI)]
      _ = S • 1 := by
          simp only [star_smul, star_one, smul_smul, S, Finset.sum_smul]
          exact Finset.sum_congr rfl fun I _ => by rw [mul_comm]
  have hS : star S = S := by simp only [S, star_sum, star_mul, star_star]
  have hy' : ∑ J ∈ words N k, ξ J • star (y J) = S • 1 := by
    have := congrArg star hy
    simpa only [star_sum, star_smul, star_star, star_one, hS] using this
  have hx : ∑ J ∈ words N k, star (y J - ξ J • 1) * (y J - ξ J • 1) = 0 := by
    have expand : ∀ J, star (y J - ξ J • 1) * (y J - ξ J • 1) = star (y J) * y J -
        ξ J • star (y J) - star (ξ J) • y J + (star (ξ J) * ξ J) • (1 : A) := fun J => by
      simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, smul_sub, smul_smul]
      rw [mul_comm (ξ J)]
      abel
    rw [Finset.sum_congr rfl fun J _ => expand J, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hyy, hy, hy', ← Finset.sum_smul]
    simp [S]
  have hzero : ∀ J ∈ words N k, y J - ξ J • 1 = 0 := by
    intro J hJ
    by_contra hne
    obtain ⟨ψ, -, hpos, hψ⟩ := exists_state_ne_zero hne
    have := congrArg ψ hx
    rw [map_sum, map_zero] at this
    exact hψ ((Finset.sum_eq_zero_iff_of_nonneg fun J _ => hpos _).1 this J hJ)
  have := congrArg star (hzero J (mem_words.2 hJ))
  rwa [star_sub, star_smul, star_one, star_zero, sub_eq_zero, hstar] at this

namespace HaarState

variable (φ : M.HaarState)

theorem sum_star_mul_h {k : ℕ} {ξ : Word N → ℂ} (hξ : M.IsFixed k ξ) {J : Word N}
    (hJ : J.length = k) : ∑ I ∈ words N k, star (ξ I) * φ.h (M.coeff I J) = star (ξ J) := by
  have := congrArg φ.h (hξ.sum_star_smul_coeff hJ)
  simpa [map_sum, map_smul, φ.one] using this

theorem isFixed_sum {k : ℕ} (s : Finset (Word N)) (col : Word N → Word N) (c : Word N → ℂ) :
    M.IsFixed k fun I => ∑ B ∈ s, φ.h (M.coeff I (col B)) * c B := by
  intro I hI
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  calc ∑ X ∈ words N k, (φ.h (M.coeff X (col B)) * c B) • M.coeff I X
      = c B • ∑ X ∈ words N k, φ.h (M.coeff X (col B)) • M.coeff I X := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun X _ => by rw [mul_comm, mul_smul]
    _ = (φ.h (M.coeff I (col B)) * c B) • 1 := by
        rw [φ.invariant k (col B) I hI, smul_smul, mul_comm]

end HaarState

theorem isFixed_cup (k : ℕ) :
    M.IsFixed (k + k) fun I => if (I.take k).reverse = I.drop k then 1 else 0 := by
  intro I hI
  obtain ⟨P, Q, rfl, hP, hQ⟩ : ∃ P Q : Word N, I = P ++ Q ∧ P.length = k ∧ Q.length = k :=
    ⟨I.take k, I.drop k, (List.take_append_drop k I).symm, by simp [hI], by simp [hI]⟩
  have hterm : ∀ X ∈ words N k, ∑ Y ∈ words N k,
      (if ((X ++ Y).take k).reverse = (X ++ Y).drop k then (1 : ℂ) else 0) •
        M.coeff (P ++ Q) (X ++ Y) = M.coeff P X * star (M.coeff Q.reverse X) := by
    intro X hX
    have hX := mem_words.1 hX
    rw [M.star_coeff (by simp [hQ, hX]), List.reverse_reverse]
    simp only [List.take_left' hX, List.drop_left' hX, M.coeff_append (hP.trans hX.symm), ite_smul,
      one_smul, zero_smul]
    rw [Finset.sum_ite_eq]
    simp [mem_words, hX]
  rw [sum_words_add, Finset.sum_congr rfl hterm,
    M.sum_coeff_mul_star_coeff_right hP (by simp [hQ])]
  beta_reduce
  rw [List.take_left' hP, List.drop_left' hP]
  by_cases h : P = Q.reverse
  · simp [h]
  · simp [h, List.reverse_eq_iff]

variable (M) in
noncomputable def levelSpan (k : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (Set.image2 M.coeff (words N k) (words N k))

instance (k : ℕ) : FiniteDimensional ℂ (M.levelSpan k) :=
  FiniteDimensional.span_of_finite ℂ ((words N k).finite_toSet.image2 _ (words N k).finite_toSet)

theorem coeff_mem_levelSpan {P Q S : Word N} (hPQ : P.length = Q.length) {k : ℕ}
    (hS : P.length + S.length = k) : M.coeff P Q ∈ M.levelSpan k := by
  have hsplit : M.coeff P Q = ∑ T ∈ words N S.length, M.coeff (P ++ S) (Q ++ T) := by
    simp only [M.coeff_append hPQ, ← Finset.mul_sum, sum_coeff_eq_one, mul_one]
  rw [hsplit]
  exact Submodule.sum_mem _ fun T hT => Submodule.subset_span
    ⟨P ++ S, by simp [mem_words, hS], Q ++ T, by simp [mem_words, mem_words.1 hT, ← hPQ, hS], rfl⟩

theorem levelSpan_le_range (k : ℕ) : M.levelSpan k ≤ Subalgebra.toSubmodule M.eval.range := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, -, Q, -, rfl⟩
  exact ⟨monomial P Q, M.eval_monomial P Q⟩

theorem star_mem_levelSpan {k : ℕ} {b : A} (hb : b ∈ M.levelSpan k) : star b ∈ M.levelSpan k := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
    simp only [Finset.mem_coe, mem_words] at hP hQ
    rw [M.star_coeff (hP.trans hQ.symm)]
    exact Submodule.subset_span
      ⟨P.reverse, by simp [mem_words, hP], Q.reverse, by simp [mem_words, hQ], rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [star_add]; exact add_mem hx hy
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

theorem levelSpan_mono {j : ℕ} {W : Word N} (h : j ≤ W.length) :
    M.levelSpan j ≤ M.levelSpan W.length := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  simp only [Finset.mem_coe, mem_words] at hP hQ
  exact coeff_mem_levelSpan (hP.trans hQ.symm) (S := W.drop j) (by simp [hP]; omega)

theorem exists_mem_levelSpan (f : Poly N) : ∃ W : Word N, M.eval f ∈ M.levelSpan W.length := by
  obtain ⟨t, c, hlen, rfl⟩ := exists_monomial_sum f
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨[], by simp⟩
  obtain ⟨p₀, -, hk⟩ := Finset.exists_mem_eq_sup t ht fun p => p.1.length
  refine ⟨p₀.1, ?_⟩
  simp only [map_sum, map_smul, M.eval_monomial]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ ?_
  have hle : p.1.length ≤ p₀.1.length := hk ▸ Finset.le_sup (f := fun p => p.1.length) hp
  exact coeff_mem_levelSpan (hlen p hp) (S := p₀.1.drop p.1.length) (by simp; omega)

theorem exists_levelSpan {ι : Type*} (s : Finset ι) (b : ι → A)
    (hb : ∀ i ∈ s, b i ∈ M.eval.range) : ∃ W : Word N, ∀ i ∈ s, b i ∈ M.levelSpan W.length := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert i s _ ih =>
    obtain ⟨W₁, h₁⟩ := ih fun j hj => hb j (Finset.mem_insert_of_mem hj)
    obtain ⟨f, hf⟩ := hb i (Finset.mem_insert_self i s)
    obtain ⟨W₂, h₂⟩ := M.exists_mem_levelSpan f
    change M.eval f = b i at hf
    rw [hf] at h₂
    rcases le_total W₁.length W₂.length with h | h
    · refine ⟨W₂, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact h₂
      · exact levelSpan_mono h (h₁ j hj)
    · refine ⟨W₁, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact levelSpan_mono h h₂
      · exact h₁ j hj

namespace HaarState

variable (φ : M.HaarState)

theorem exchange (P Q R T : Word N) :
    ∑ K ∈ words N P.length, φ.h (M.coeff (R ++ K) (T ++ Q)) • M.coeff P K =
      ∑ J ∈ words N R.length, φ.h (M.coeff (J ++ P) (T ++ Q)) • star (M.coeff J R) := by
  have hinv := φ.invariant (R.length + P.length) (T ++ Q)
  symm
  calc ∑ J ∈ words N R.length, φ.h (M.coeff (J ++ P) (T ++ Q)) • star (M.coeff J R)
      = ∑ J ∈ words N R.length, star (M.coeff J R) *
          ∑ X ∈ words N (R.length + P.length), φ.h (M.coeff X (T ++ Q)) • M.coeff (J ++ P) X := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [hinv (J ++ P) (by simp [mem_words.1 hJ]), mul_smul_comm, mul_one]
    _ = ∑ J ∈ words N R.length, ∑ L ∈ words N R.length, ∑ K ∈ words N P.length,
          φ.h (M.coeff (L ++ K) (T ++ Q)) • (star (M.coeff J R) * M.coeff J L * M.coeff P K) := by
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [sum_words_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [M.coeff_append ((mem_words.1 hJ).trans (mem_words.1 hL).symm), mul_smul_comm, mul_assoc]
    _ = ∑ L ∈ words N R.length, ∑ K ∈ words N P.length, φ.h (M.coeff (L ++ K) (T ++ Q)) •
          ((∑ J ∈ words N R.length, star (M.coeff J R) * M.coeff J L) * M.coeff P K) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.sum_mul, Finset.smul_sum]
    _ = _ := by
        rw [Finset.sum_congr rfl fun L hL => by
          rw [M.sum_star_coeff_mul_coeff rfl (mem_words.1 hL)]]
        simp only [ite_mul, one_mul, zero_mul, smul_ite, smul_zero]
        rw [Finset.sum_comm]
        simp [mem_words]

theorem eq_zero_of_partialTrace {k : ℕ} {v : Word N → ℂ}
    (hv : ∀ P ∈ words N k,
      ∑ R ∈ words N k, ∑ Q ∈ words N k, φ.h (M.coeff (R ++ P) (R ++ Q)) * v Q = 0) :
    ∀ P ∈ words N k, v P = 0 := by
  classical
  set w : Word N → Word N → ℂ := fun R I => ∑ B ∈ words N k, φ.h (M.coeff I (R ++ B)) * v B
  have hpair : ∀ R ∈ words N k, ∀ ξ : Word N → ℂ, M.IsFixed (k + k) ξ →
      ∑ I ∈ words N (k + k), star (ξ I) * w R I = ∑ B ∈ words N k, v B * star (ξ (R ++ B)) := by
    intro R hR ξ hξ
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← φ.sum_star_mul_h hξ (by simp [mem_words.1 hR, mem_words.1 hB]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun I _ => by ring
  have hw0 : ∀ R ∈ words N k, ∀ I ∈ words N (k + k), w R I = 0 := by
    have hsum : ∑ R ∈ words N k, ∑ I ∈ words N (k + k), star (w R I) * w R I = 0 := by
      rw [Finset.sum_congr rfl fun R hR => hpair R hR (w R) (φ.isFixed_sum (words N k) (R ++ ·) v),
        Finset.sum_comm]
      refine Finset.sum_eq_zero fun B hB => ?_
      rw [← Finset.mul_sum, ← star_sum]
      simp only [w]
      rw [hv B hB, star_zero, mul_zero]
    intro R hR I hI
    have hnn : ∀ R I, 0 ≤ star (w R I) * w R I := fun R I => star_mul_self_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun R _ => Finset.sum_nonneg fun I _ => hnn R I).1
      hsum R hR
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun I _ => hnn R I).1 h1 I hI
    simpa using h2
  intro P hP
  have hPr : P.reverse ∈ words N k := by simpa [mem_words] using hP
  have := hpair P.reverse hPr _ (isFixed_cup (M := M) k)
  rw [Finset.sum_eq_zero fun I hI => by rw [hw0 _ hPr I hI, mul_zero]] at this
  have hc : ∀ B ∈ words N k, v B * star (if ((P.reverse ++ B).take k).reverse =
      (P.reverse ++ B).drop k then (1 : ℂ) else 0) = if P = B then v B else 0 := by
    intro B hB
    have hl : P.reverse.length = k := mem_words.1 hPr
    rw [List.take_left' hl, List.drop_left' hl, List.reverse_reverse]
    by_cases h : P = B <;> simp [h]
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq] at this
  simpa [hP] using this.symm

theorem exists_reproducing (k : ℕ) : ∃ a : Word N → Word N → ℂ, ∀ P ∈ words N k, ∀ Q ∈ words N k,
    φ.h (M.eval (∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T) * M.coeff P Q) =
      if P = Q then 1 else 0 := by
  classical
  let Φ : Poly N →ₗ[ℂ] Matrix (words N k) (words N k) ℂ :=
    { toFun g := Matrix.of fun P Q => φ.h (M.eval g * M.coeff P Q)
      map_add' f g := by ext; simp [add_mul]
      map_smul' c g := by ext; simp }
  have hΦ : ∀ g (P Q : words N k), Φ g P Q = φ.h (M.eval g * M.coeff P Q) := fun _ _ _ => rfl
  let ψ : (Word N → Word N → ℂ) →ₗ[ℂ] Poly N :=
    { toFun a := ∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T
      map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c a := by simp [Finset.smul_sum, smul_smul] }
  have hmono : ∀ J ∈ words N k, ∀ T ∈ words N k, Φ (monomial J T) ∈ LinearMap.range (Φ ∘ₗ ψ) := by
    intro J hJ T hT
    refine ⟨fun R' T' => if R' = J then if T' = T then 1 else 0 else 0, ?_⟩
    simp [ψ, hJ, hT]
  let χ : Poly N := ∑ R ∈ words N k, monomial R R
  have hχ : M.eval χ = ∑ R ∈ words N k, M.coeff R R := by simp [χ, map_sum, M.eval_monomial]
  have hχmem : Φ χ ∈ LinearMap.range (Φ ∘ₗ ψ) := by
    simp only [χ, map_sum]
    exact Submodule.sum_mem _ fun R hR => hmono R hR R hR
  have hz : ∀ P Q : words N k, Φ χ P Q = ∑ R ∈ words N k, φ.h (M.coeff (R ++ P) (R ++ Q)) := by
    intro P Q
    rw [hΦ, hχ, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun R _ => by rw [M.coeff_append rfl]
  have hunit : IsUnit (Φ χ) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    have key : ∀ u : words N k → ℂ, (Φ χ).mulVec u = 0 → u = 0 := by
      intro u hu
      let v : Word N → ℂ := fun I => if h : I ∈ words N k then u ⟨I, h⟩ else 0
      have hv := φ.eq_zero_of_partialTrace (v := v) fun P hP => by
        have := congrFun hu ⟨P, hP⟩
        simp only [Matrix.mulVec, dotProduct, hz, Pi.zero_apply, Finset.sum_mul] at this
        rw [Finset.sum_comm, ← Finset.sum_coe_sort (words N k)
          (fun Q => ∑ R ∈ words N k, φ.h (M.coeff (R ++ P) (R ++ Q)) * v Q), ← this]
        exact Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun R _ => by simp [v, Q.2]
      funext P
      simpa [v, P.2] using hv P.1 P.2
    intro u u' huu
    exact sub_eq_zero.1 (key _ (by rw [Matrix.mulVec_sub, huu, sub_self]))
  have hstep : ∀ R ∈ words N k, ∀ T ∈ words N k, Φ χ * Φ (monomial R T) =
      Φ (∑ J ∈ words N k, φ.h (M.eval χ * star (M.coeff J R)) • monomial J T) := by
    intro R hR T hT
    have hRT : R.length = T.length := (mem_words.1 hR).trans (mem_words.1 hT).symm
    ext P Q
    symm
    calc Φ (∑ J ∈ words N k, φ.h (M.eval χ * star (M.coeff J R)) • monomial J T) P Q
        = ∑ J ∈ words N R.length,
            φ.h (M.coeff (J ++ P) (T ++ Q)) * φ.h (M.eval χ * star (M.coeff J R)) := by
          rw [mem_words.1 hR]
          simp only [hΦ, map_sum, map_smul, M.eval_monomial, Finset.sum_mul, smul_mul_assoc,
            smul_eq_mul]
          exact Finset.sum_congr rfl fun J hJ => by
            rw [M.coeff_append ((mem_words.1 hJ).trans (mem_words.1 hT).symm), mul_comm]
      _ = φ.h (M.eval χ * ∑ J ∈ words N R.length,
            φ.h (M.coeff (J ++ P) (T ++ Q)) • star (M.coeff J R)) := by
          simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
      _ = φ.h (M.eval χ * ∑ K ∈ words N k, φ.h (M.coeff (R ++ K) (T ++ Q)) • M.coeff P K) := by
          rw [← φ.exchange, mem_words.1 P.2]
      _ = (Φ χ * Φ (monomial R T)) P Q := by
          rw [Matrix.mul_apply]
          simp only [hΦ, M.eval_monomial]
          rw [Finset.sum_coe_sort (words N k)
            (fun K => φ.h (M.eval χ * M.coeff P K) * φ.h (M.coeff R T * M.coeff K Q))]
          simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun K _ => by rw [M.coeff_append hRT, mul_comm]
  have hmaps : ∀ Y ∈ LinearMap.range (Φ ∘ₗ ψ), Φ χ * Y ∈ LinearMap.range (Φ ∘ₗ ψ) := by
    rintro _ ⟨a, rfl⟩
    simp only [ψ, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Matrix.mul_sum, Matrix.mul_smul]
    refine Submodule.sum_mem _ fun R hR => Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
    rw [hstep R hR T hT, map_sum]
    exact Submodule.sum_mem _ fun J hJ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hmono J hJ T hT)
  let L : LinearMap.range (Φ ∘ₗ ψ) →ₗ[ℂ] LinearMap.range (Φ ∘ₗ ψ) :=
    (LinearMap.mulLeft ℂ (Φ χ)).restrict hmaps
  have hL : ∀ Y, (L Y : Matrix (words N k) (words N k) ℂ) = Φ χ * Y := fun _ => rfl
  have hinj : Function.Injective L := fun a b hab =>
    Subtype.ext (hunit.mul_left_cancel (by rw [← hL, ← hL, hab]))
  obtain ⟨Y, hY⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨Φ χ, hχmem⟩
  have hY1 : (Y : Matrix (words N k) (words N k) ℂ) = 1 :=
    hunit.mul_left_cancel (by rw [← hL, hY, mul_one])
  obtain ⟨a, ha⟩ := Y.2
  refine ⟨a, fun P hP Q hQ => ?_⟩
  have := congrFun (congrFun (ha.trans hY1) ⟨P, hP⟩) ⟨Q, hQ⟩
  rw [LinearMap.comp_apply, hΦ, Matrix.one_apply] at this
  refine this.trans ?_
  simp [Subtype.ext_iff]

theorem reproduce {k : ℕ} {a : Word N → Word N → ℂ}
    (ha : ∀ P ∈ words N k, ∀ Q ∈ words N k,
      φ.h (M.eval (∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T) * M.coeff P Q) =
        if P = Q then 1 else 0)
    {b : A} (hb : b ∈ M.levelSpan k) :
    ∑ R ∈ words N k, ∑ T ∈ words N k,
      a R T • ∑ J ∈ words N k, φ.h (M.coeff J T * b) • star (M.coeff J R) = b := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
    simp only [Finset.mem_coe] at hP hQ
    symm
    calc M.coeff P Q
        = ∑ K ∈ words N k, (if K = Q then (1 : ℂ) else 0) • M.coeff P K := by
          simp [hQ]
      _ = ∑ R ∈ words N k, ∑ T ∈ words N k, a R T • ∑ K ∈ words N k,
            φ.h (M.coeff (R ++ K) (T ++ Q)) • M.coeff P K := by
          rw [Finset.sum_congr rfl fun K hK => by rw [← ha K hK Q hQ]]
          simp only [map_sum, map_smul, M.eval_monomial, Finset.sum_mul, smul_mul_assoc,
            smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T hT => Finset.sum_congr rfl fun K _ => by
            rw [M.coeff_append ((mem_words.1 hR).trans (mem_words.1 hT).symm)]
      _ = _ := by
          refine Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun T hT => ?_
          have hx := φ.exchange P Q R T
          rw [mem_words.1 hP, mem_words.1 hR] at hx
          rw [hx]
          congr 1
          exact Finset.sum_congr rfl fun J hJ => by
            rw [M.coeff_append ((mem_words.1 hJ).trans (mem_words.1 hT).symm)]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, smul_add]
    rw [hx, hy]
  | smul c x _ hx =>
    simp only [mul_smul_comm, map_smul, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
    conv_rhs => rw [← hx, Finset.smul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    conv_rhs => rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun T _ => smul_comm _ _ _

end HaarState

theorem woronowicz_1987_haarState_faithful (φ : M.HaarState) : φ.IsFaithful := by
  intro f hf
  have hvec : φ.vec f = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, φ.norm_vec_sq, hf, Complex.zero_re]
  have horth : ∀ X Y : Word N, φ.h (M.coeff X Y * M.eval f) = 0 := by
    intro X Y
    by_cases hXY : X.length = Y.length
    · have hstar : M.coeff X Y = star (M.eval (monomial X.reverse Y.reverse)) := by
        rw [M.eval_monomial, M.star_coeff (by simpa using hXY), List.reverse_reverse,
          List.reverse_reverse]
      rw [hstar, ← φ.inner_vec, hvec, inner_zero_right]
    · rw [M.coeff_of_length_ne hXY, zero_mul, map_zero]
  obtain ⟨W, hW⟩ := M.exists_mem_levelSpan f
  obtain ⟨a, ha⟩ := φ.exists_reproducing W.length
  rw [← φ.reproduce ha hW]
  simp only [horth, zero_smul, Finset.sum_const_zero, smul_zero]

end MagicUnitary

end MaxQSub.General
