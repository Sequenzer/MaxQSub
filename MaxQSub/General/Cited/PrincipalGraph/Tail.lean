import MaxQSub.General.Cited.PrincipalGraph.Graph

namespace MaxQSub.General

open Matrix

variable {N : ℕ}

theorem length_level_two_mul (k : ℕ) : (level (2 * k)).2 = k := by
  rw [level_two_mul]

theorem level_fst_even (k t : ℕ) : (level (2 * k + 2 * t)).1 = false := by
  rw [level_fst]
  simp only [decide_eq_false_iff_not]
  omega

theorem level_fst_odd (k t : ℕ) : (level (2 * k + 2 * t + 1)).1 = true := by
  rw [level_fst]
  simp only [decide_eq_true_eq]
  omega

theorem ent_zero {m n : ℕ} (I J : Word N) :
    ent (0 : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ) I J = 0 := by
  simp [ent]

theorem ent_addStrand_even {a : ℕ} (h : (level a).1 = false) (X : HomMat N (level a) (level a)) :
    ent (addStrand a a X) = ent (extendRect X) :=
  ent_tensorX_even _ h X

theorem ent_addStrand_odd {a : ℕ} (h : (level a).1 = true) (X : HomMat N (level a) (level a)) :
    ent (addStrand a a X) = ent X :=
  ent_tensorX_odd _ h X

theorem ent_padL (t : ℕ) (y : HomMat N (level 0) (level (2 * t))) :
    ∀ k (I J K : Word N), I.length = k →
      ent (padL t k y) (I ++ J) K = if I = K then ent y J [] else 0
  | 0, I, J, K, hI => by
    rw [List.length_eq_zero_iff.1 hI, List.nil_append]
    show ent y J K = _
    by_cases hK : K = []
    · rw [hK, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm hK)]
      exact ent_eq_zero _ fun h => hK (List.length_eq_zero_iff.1 h.2)
  | k + 1, I, J, K, hI => by
    obtain ⟨c, I', rfl⟩ := List.exists_cons_of_length_eq_add_one hI
    show ent (leftX (level (2 * k)) (level (2 * t + 2 * k)) (padL t k y)) _ _ = _
    rw [ent_leftX]
    cases K with
    | nil => rw [ent_eq_zero _ (by simp), ite_eq_right (List.cons_ne_nil _ _)]
    | cons d K' =>
      rw [List.cons_append, ent_consMat, ent_padL t y k I' J K' (by simpa using hI)]
      by_cases hcd : c = d <;> by_cases hIK : I' = K' <;> simp [hcd, hIK]

theorem ent_strands {k : ℕ} (p : HomMat N (level (2 * k)) (level (2 * k))) :
    ∀ t (I I' J J' : Word N), J.length = t → J'.length = t →
      ent (strands (2 * k) (2 * t) p) (I ++ J) (I' ++ J') = if J = J' then ent p I I' else 0
  | 0, I, I', J, J', hJ, hJ' => by
    rw [List.length_eq_zero_iff.1 hJ, List.length_eq_zero_iff.1 hJ', List.append_nil,
      List.append_nil, ite_eq_left rfl]
    rfl
  | t + 1, I, I', J, J', hJ, hJ' => by
    obtain ⟨J₀, c, rfl⟩ := (List.eq_nil_or_concat' J).resolve_left fun h => by simp [h] at hJ
    obtain ⟨J₀', d, rfl⟩ := (List.eq_nil_or_concat' J').resolve_left fun h => by simp [h] at hJ'
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hJ hJ'
    show ent (addStrand (2 * k + 2 * t + 1) (2 * k + 2 * t + 1)
      (addStrand (2 * k + 2 * t) (2 * k + 2 * t) (strands (2 * k) (2 * t) p))) _ _ = _
    rw [ent_addStrand_odd (level_fst_odd k t), ent_addStrand_even (level_fst_even k t),
      ← List.append_assoc, ← List.append_assoc, ent_extendRect, ent_strands p t I I' J₀ J₀' hJ hJ']
    have hiff : J₀ ++ [c] = J₀' ++ [d] ↔ J₀ = J₀' ∧ c = d := by
      refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      exact ⟨h1, by simpa using h2⟩
    by_cases hcd : c = d <;> by_cases hJJ : J₀ = J₀' <;> simp [hiff, hcd, hJJ]

theorem sum_words_congr {E : Type*} [AddCommMonoid E] {n n' : ℕ} (h : n = n') (f : Word N → E) :
    ∑ M ∈ words N n, f M = ∑ M ∈ words N n', f M := by
  subst h
  rfl

theorem ent_padL_mul {t k : ℕ} (y : HomMat N (level 0) (level (2 * t)))
    (p : HomMat N (level (2 * k)) (level (2 * k))) {I : Word N} (hI : I.length = k) (J K : Word N) :
    ent (padL t k y * p) (I ++ J) K = ent y J [] * ent p I K := by
  rw [ent_mul, sum_words_congr (length_level_two_mul k)]
  simp_rw [ent_padL t y k I J _ hI, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_words.2 hI)]

theorem ent_castL_mul {a m m' : ℕ} (h : m = m') (X : HomMat N (level a) (level m))
    (p : HomMat N (level a) (level a)) : ent (castL h X * p) = ent (X * p) := by
  subst h
  rfl

theorem strands_mul_padL (t k : ℕ) (h : 2 * t + 2 * k = 2 * k + 2 * t)
    (y : HomMat N (level 0) (level (2 * t))) (p : HomMat N (level (2 * k)) (level (2 * k))) :
    strands (2 * k) (2 * t) p * castL h (padL t k y) = castL h (padL t k y) * p := by
  have hw : (level (2 * k + 2 * t)).2 = k + t := by
    rw [show 2 * k + 2 * t = 2 * (k + t) by ring, length_level_two_mul]
  refine ext_ent fun L K => ?_
  by_cases hLK : L.length = k + t ∧ K.length = k
  swap
  · rw [ent_eq_zero _ (by rw [hw, length_level_two_mul]; exact hLK),
      ent_eq_zero _ (by rw [hw, length_level_two_mul]; exact hLK)]
  rw [← List.take_append_drop k L, ent_castL_mul,
    ent_padL_mul y p (by rw [List.length_take]; omega), ent_mul, sum_words_congr hw]
  simp_rw [ent_castL]
  have hJ : (L.drop k).length = t := by rw [List.length_drop]; omega
  rw [Finset.sum_eq_single (K ++ L.drop k)]
  · rw [ent_strands p t _ _ _ _ hJ hJ, ite_eq_left rfl, ← List.append_nil (L.drop k),
      ent_padL t y k _ _ _ hLK.2, ite_eq_left rfl, mul_comm]
  · intro M hM hne
    rw [mem_words] at hM
    rw [← List.take_append_drop k M, ent_strands p t _ _ _ _ hJ (by rw [List.length_drop]; omega),
      ent_padL t y k _ _ _ (by rw [List.length_take]; omega)]
    by_cases h1 : L.drop k = M.drop k
    · by_cases h2 : M.take k = K
      · exact absurd (by rw [← List.take_append_drop k M, h1, h2]) hne
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h
    exact absurd (mem_words.2 (by rw [List.length_append, hLK.2, hJ])) h

theorem eq_zero_of_padL_mul {t k : ℕ} (h : 2 * t + 2 * k = 2 * k + 2 * t)
    {y : HomMat N (level 0) (level (2 * t))} {p : HomMat N (level (2 * k)) (level (2 * k))}
    (hp : p ≠ 0) (hy : castL h (padL t k y) * p = 0) : y = 0 := by
  obtain ⟨g, g', hgg⟩ : ∃ g g', p g g' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hp (Matrix.ext hc)
  have hlen : (List.ofFn g).length = k := by rw [List.length_ofFn, length_level_two_mul]
  refine ext_ent fun J K => ?_
  rw [ent_zero]
  by_cases hK : K = []
  · subst hK
    have := congrArg (fun X => ent X (List.ofFn g ++ J) (List.ofFn g')) hy
    simp only [ent_castL_mul, ent_padL_mul y p hlen, ent_ofFn, ent_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hgg
  · exact ent_eq_zero _ fun h => hK (List.length_eq_zero_iff.1 h.2)

namespace Category

variable {C : Category N}

theorem castL_mem {a m m' : ℕ} (h : m = m') {X : HomMat N (level a) (level m)}
    (hX : X ∈ C.hom a m) : castL h X ∈ C.hom a m' := by
  subst h
  exact hX

theorem padL_mem (t : ℕ) {y : HomMat N (level 0) (level (2 * t))} (hy : y ∈ C.hom 0 (2 * t)) :
    ∀ k, padL t k y ∈ C.hom (2 * k) (2 * t + 2 * k)
  | 0 => hy
  | k + 1 => C.addLetter_mem (padL_mem t hy k)

theorem finrank_hom_le_corner (k t : ℕ) {p : HomMat N (level (2 * k)) (level (2 * k))}
    (hp : p ∈ C.hom (2 * k) (2 * k)) (hidem : p * p = p) (hp0 : p ≠ 0) :
    Module.finrank ℂ (C.hom 0 (2 * t)) ≤
      Module.finrank ℂ (C.corner (2 * k) (2 * k + 2 * t) (strands (2 * k) (2 * t) p) p) := by
  have h : 2 * t + 2 * k = 2 * k + 2 * t := by ring
  let R : HomMat N (level (2 * k)) (level (2 * k + 2 * t)) →ₗ[ℂ]
      HomMat N (level (2 * k)) (level (2 * k + 2 * t)) :=
    { toFun X := X * p
      map_add' X Y := Matrix.add_mul X Y p
      map_smul' c X := Matrix.smul_mul c X p }
  let Φ := R ∘ₗ castL h ∘ₗ padL t k
  have hΦ : ∀ y, Φ y = castL h (padL t k y) * p := fun _ => rfl
  have hmem : ∀ y : C.hom 0 (2 * t), Φ y ∈ C.corner (2 * k) (2 * k + 2 * t)
      (strands (2 * k) (2 * t) p) p := fun y => by
    rw [hΦ]
    refine ⟨C.mul_mem rfl (castL_mem h (padL_mem t y.2 k)) hp, ?_⟩
    rw [← Matrix.mul_assoc, strands_mul_padL]
    simp only [Matrix.mul_assoc, hidem]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (Φ.domRestrict (C.hom 0 (2 * t))).codRestrict _ hmem) fun y y' hyy => ?_
  have hd : Φ y = Φ y' := congrArg Subtype.val hyy
  rw [← sub_eq_zero, ← map_sub, hΦ] at hd
  exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_padL_mul h hp0 hd))

theorem walks_root_le {v : C.V} {k : ℕ} (hv : C.depth v = 2 * k) (t : ℕ) :
    C.principalGraph.walks (2 * t) C.principalGraph.root C.principalGraph.root ≤
      C.principalGraph.walks (2 * t) v v := by
  rw [walks_root_root]
  have hw := walks_cls (C.rep v) (2 * t) v
  rw [cls_rep] at hw
  rw [hw]
  have key : ∀ a : C.Node, a.1 = 2 * k →
      Module.finrank ℂ (C.hom 0 (2 * t)) ≤ C.homDim a (a.1 + 2 * t) (strands a.1 (2 * t) a.p) := by
    intro a ha
    unfold homDim
    rw [ite_eq_left (level_fst_eq_iff.2 (by omega))]
    obtain ⟨s, p, hp⟩ := a
    simp only at ha
    subst ha
    exact finrank_hom_le_corner k t hp.1 hp.2.1.isIdempotentElem.eq hp.2.2.1
  exact key (C.rep v) ((rep_fst v).trans hv)

theorem walks_le_four_pow {n : ℕ} (hst : ∀ m, n ≤ m → C.principalGraph.IsStable m)
    [Infinite C.principalGraph.V] (t : ℕ) :
    C.principalGraph.walks (2 * t) C.principalGraph.root C.principalGraph.root ≤ 4 ^ t := by
  obtain ⟨v, hv⟩ := RootedGraph.exists_depth (Γ := C.principalGraph) (2 * (n + 1 + 2 * t))
  calc _ ≤ C.principalGraph.walks (2 * t) v v := walks_root_le hv t
    _ ≤ 2 ^ (2 * t) := RootedGraph.walks_le_two_pow hst (2 * t) v v (by rw [hv]; omega)
    _ = 4 ^ t := by rw [pow_mul]; norm_num

variable (C) in
theorem popa_1995_tail {n : ℕ} (h6 : C.principalGraph.IsPath 6)
    (hst : ∀ m, n ≤ m → C.principalGraph.IsStable m) (hinf : Infinite C.principalGraph.V) :
    ∀ d, C.principalGraph.IsPath d :=
  RootedGraph.isPath_of_walks_le h6 (walks_le_four_pow hst)

end Category

end MaxQSub.General
