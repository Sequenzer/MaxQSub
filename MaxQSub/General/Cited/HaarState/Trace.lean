import MaxQSub.General.Cited.HaarState.Faithful

namespace MaxQSub.General

variable {N : ℕ} {A : Type} [CStarAlgebra A]

theorem trace_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type*}
    (s : Finset ι) (y : ι → V →ₗ[ℂ] ℂ) (w : ι → V) (h : ∀ v, ∑ i ∈ s, y i v • w i = v)
    (T : V →ₗ[ℂ] V) : LinearMap.trace ℂ V T = ∑ i ∈ s, y i (T (w i)) := by
  have hT : T = ∑ i ∈ s, (y i).smulRight (T (w i)) := by
    ext v
    conv_lhs => rw [← h v]
    simp [map_sum, map_smul]
  conv_lhs => rw [hT, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_smulRight _ _

namespace MagicUnitary

variable {M : MagicUnitary N A}

namespace HaarState

variable (φ : M.HaarState)

theorem star_h {x : A} (hx : x ∈ M.eval.range) : star (φ.h x) = φ.h (star x) := by
  obtain ⟨g, rfl⟩ := M.eval.mem_range.1 hx
  simpa using φ.star_map_star_mul 1 g

theorem reproduce_star {k : ℕ} {a : Word N → Word N → ℂ}
    (ha : ∀ P ∈ words N k, ∀ Q ∈ words N k,
      φ.h (M.eval (∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T) * M.coeff P Q) =
        if P = Q then 1 else 0)
    {b : A} (hb : b ∈ M.levelSpan k) :
    ∑ R ∈ words N k, ∑ T ∈ words N k, ∑ J ∈ words N k,
      (star (a R T) * φ.h (b * star (M.coeff J T))) • M.coeff J R = b := by
  have h := congrArg star (φ.reproduce ha (M.star_mem_levelSpan hb))
  rw [star_star] at h
  conv_rhs => rw [← h]
  simp only [star_sum, star_smul, star_star, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl
    fun J _ => ?_
  have hmem : M.coeff J T * star b ∈ M.eval.range :=
    mul_mem ⟨monomial J T, M.eval_monomial J T⟩ (M.levelSpan_le_range k (M.star_mem_levelSpan hb))
  rw [star_mul', φ.star_h hmem, star_mul, star_star]

theorem sum_trace_terms {k : ℕ} (a : Word N → Word N → ℂ) (x : A) :
    ∑ R ∈ words N k, ∑ T ∈ words N k, ∑ J ∈ words N k,
      star (a R T) * φ.h (x * M.coeff J R * star (M.coeff J T)) =
        star (∑ R ∈ words N k, a R R) * φ.h x := by
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hT : ∀ T ∈ words N k, ∑ J ∈ words N k,
      star (a R T) * φ.h (x * M.coeff J R * star (M.coeff J T)) =
        if R = T then star (a R T) * φ.h x else 0 := by
    intro T hT
    simp_rw [mul_assoc x]
    rw [← Finset.mul_sum, ← map_sum, ← Finset.mul_sum,
      M.sum_coeff_mul_star_coeff (mem_words.1 hR) (mem_words.1 hT)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hT, Finset.sum_ite_eq]
  simp [hR]

theorem trace_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ι : V →ₗ[ℂ] A) (hι : Function.Injective ι) {k : ℕ} {a : Word N → Word N → ℂ}
    (ha : ∀ P ∈ words N k, ∀ Q ∈ words N k,
      φ.h (M.eval (∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T) * M.coeff P Q) =
        if P = Q then 1 else 0)
    (hV : ∀ v, ι v ∈ M.levelSpan k)
    (hgen : ∀ J ∈ words N k, ∀ R ∈ words N k, ∃ v, ι v = M.coeff J R)
    (T : V →ₗ[ℂ] V) (x : A) (hT : ∀ v, ι (T v) = x * ι v) :
    LinearMap.trace ℂ V T = star (∑ R ∈ words N k, a R R) * φ.h x := by
  choose! w hw using hgen
  let y : Word N × Word N × Word N → V →ₗ[ℂ] ℂ := fun i =>
    star (a i.1 i.2.1) • (φ.h ∘ₗ LinearMap.mulRight ℂ (star (M.coeff i.2.2 i.2.1)) ∘ₗ ι)
  have hdec : ∀ v, ∑ i ∈ words N k ×ˢ words N k ×ˢ words N k, y i v • w i.2.2 i.1 = v := by
    intro v
    apply hι
    rw [map_sum]
    simp only [Finset.sum_product, map_smul, y, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, smul_eq_mul]
    conv_rhs => rw [← φ.reproduce_star ha (hV v)]
    exact Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl
      fun J hJ => by rw [hw J hJ R hR]
  rw [trace_eq_sum _ y _ hdec, ← φ.sum_trace_terms a x]
  simp only [Finset.sum_product, y, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, smul_eq_mul, hT]
  exact Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl
    fun J hJ => by rw [hw J hJ R hR]

theorem finrank_levelSpan_le {C : ℝ}
    (hC : ∀ f, ‖(perm 1).eval f‖ ^ 2 ≤ C * (φ.h (star (M.eval f) * M.eval f)).re) (k : ℕ) :
    (Module.finrank ℂ (M.levelSpan k) : ℝ) ≤ C := by
  obtain ⟨a, ha⟩ := φ.exists_reproducing k
  set g : Poly N := ∑ R ∈ words N k, ∑ T ∈ words N k, a R T • monomial R T
  set D := ∑ R ∈ words N k, a R R
  have hdim : (Module.finrank ℂ (M.levelSpan k) : ℂ) = star D := by
    rw [← LinearMap.trace_one, φ.trace_eq (M.levelSpan k).subtype Subtype.val_injective ha
      (fun v => v.2)
      (fun J hJ R hR => ⟨⟨M.coeff J R, Submodule.subset_span ⟨J, hJ, R, hR, rfl⟩⟩, rfl⟩)
      1 1 (fun v => by simp), φ.one, mul_one]
  have hε : (perm 1).eval g = D := by
    simp only [g, map_sum, map_smul, (perm 1).eval_monomial]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [Finset.sum_congr rfl fun T hT => by
      rw [perm_coeff 1 ((mem_words.1 hR).trans (mem_words.1 hT).symm)]]
    simp [hR]
  obtain ⟨f, hf, hf'⟩ := M.exists_star g
  have hstar : star (M.eval g) =
      ∑ R ∈ words N k, ∑ T ∈ words N k, star (a R T) • M.coeff R.reverse T.reverse := by
    simp only [g, map_sum, map_smul, M.eval_monomial, star_sum, star_smul]
    exact Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun T hT => by
      rw [M.star_coeff ((mem_words.1 hR).trans (mem_words.1 hT).symm)]
  have hnorm : φ.h (star (M.eval f) * M.eval f) = star D := by
    rw [← hf, star_star, hstar]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, D, star_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [Finset.sum_congr rfl fun T hT => by
      rw [ha _ (by simpa [mem_words] using hR) _ (by simpa [mem_words] using hT)]]
    simp [hR, List.reverse_inj]
  have h1 := hC f
  rw [hnorm, ← hf' 1, hε, ← hdim] at h1
  simp only [Complex.norm_natCast, Complex.natCast_re] at h1
  have hC0 : 1 ≤ C := by simpa [φ.one] using hC 1
  by_contra hlt
  nlinarith

end HaarState

theorem neshveyevTuset_2013_theorem_1_4_3_finite (φ : M.HaarState) {C : ℝ}
    (hC : ∀ f, ‖(perm 1).eval f‖ ^ 2 ≤ C * (φ.h (star (M.eval f) * M.eval f)).re) :
    FiniteDimensional ℂ M.eval.range := by
  classical
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := ⌊C⌋₊) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  obtain ⟨W, hW⟩ := M.exists_levelSpan s (fun i => (i : A)) fun i _ => i.2
  let f : s → M.levelSpan W.length := fun i => ⟨((i : M.eval.range) : A), hW i i.2⟩
  have hli : LinearIndependent ℂ f :=
    LinearIndependent.of_comp (M.levelSpan W.length).subtype
      (hs.map' M.eval.range.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  exact Nat.le_floor ((Nat.cast_le.2 hcard).trans (φ.finrank_levelSpan_le hC _))

theorem vanDaele_1997_theorem_2_2_regularTrace (φ : M.HaarState) [FiniteDimensional ℂ M.eval.range]
    (a : M.eval.range) :
    (Module.finrank ℂ M.eval.range : ℂ) * φ.h a =
      LinearMap.trace ℂ M.eval.range (LinearMap.mulLeft ℂ a) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℂ) (M := M.eval.range)
  obtain ⟨W, hW⟩ := M.exists_levelSpan Finset.univ (fun i => (v i : A)) fun i _ => (v i).2
  have hle : Submodule.span ℂ (Set.range v) ≤
      (M.levelSpan W.length).comap M.eval.range.val.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hW i (Finset.mem_univ i))
  have hV : ∀ x : M.eval.range, (x : A) ∈ M.levelSpan W.length := fun x =>
    hle (hv ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := φ.exists_reproducing W.length
  have hgen : ∀ J ∈ words N W.length, ∀ R ∈ words N W.length,
      ∃ x : M.eval.range, M.eval.range.val.toLinearMap x = M.coeff J R :=
    fun J _ R _ => ⟨⟨M.coeff J R, monomial J R, M.eval_monomial J R⟩, rfl⟩
  have h1 := φ.trace_eq M.eval.range.val.toLinearMap Subtype.val_injective hc hV hgen 1 1
    (fun x => by simp)
  rw [LinearMap.trace_one, φ.one, mul_one] at h1
  rw [h1, φ.trace_eq M.eval.range.val.toLinearMap Subtype.val_injective hc hV hgen
    (LinearMap.mulLeft ℂ a) a fun _ => rfl]

end MagicUnitary

end MaxQSub.General
