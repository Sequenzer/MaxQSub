import MaxQSub.General.Cited.PrincipalGraph.Graph

namespace MaxQSub.General

open Matrix

open scoped ComplexOrder

variable {N : ℕ}

theorem level_add_two_fst (m : ℕ) : (level (m + 2)).1 = (level m).1 := next_next_fst _

theorem tensorX_eq_zero (hN : 0 < N) {ℓ ℓ' : Level} (h : ℓ.1 = ℓ'.1) {x : HomMat N ℓ ℓ'}
    (hx : tensorX ℓ ℓ' x = 0) : x = 0 := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> cases h
  · change extendRect x = 0 at hx
    refine Matrix.ext fun (g : Fin b → Fin N) (g' : Fin a → Fin N) => ?_
    have := congrFun (congrFun hx (Fin.snoc (α := fun _ => Fin N) g ⟨0, hN⟩))
      (Fin.snoc (α := fun _ => Fin N) g' ⟨0, hN⟩)
    simpa [extendRect] using this
  · exact hx

theorem addStrand_eq_zero (hN : 0 < N) {a b : ℕ} (h : (level a).1 = (level b).1)
    {x : HomMat N (level a) (level b)} (hx : addStrand a b x = 0) : x = 0 :=
  tensorX_eq_zero hN h hx

def strandLin (a b : ℕ) :
    HomMat N (level a) (level b) →ₗ[ℂ] HomMat N (level (a + 1)) (level (b + 1)) where
  toFun := addStrand a b
  map_add' := addStrand_add
  map_smul' := addStrand_smul

namespace Category

variable (C : Category N)

def lower (m : ℕ) : Submodule ℂ (HomMat N (level (m + 2)) (level (m + 2))) :=
  Submodule.span ℂ {x | ∃ u ∈ C.hom m (m + 2), ∃ v ∈ C.hom m (m + 2), x = u * vᴴ}

def good (m : ℕ) : Submodule ℂ (HomMat N (level (m + 2)) (level (m + 2))) :=
  C.lower m ⊔ (C.hom (m + 1) (m + 1)).map (strandLin (m + 1) (m + 1))

variable {C}

theorem lower_le (m : ℕ) : C.lower m ≤ C.hom (m + 2) (m + 2) :=
  Submodule.span_le.2 fun _ ⟨_, hu, _, hv, e⟩ => e ▸
    C.mul_mem (level_add_two_fst m) hu (C.conjTranspose_mem (level_add_two_fst m).symm hv)

theorem mul_mem_lower {m : ℕ} {X i : HomMat N (level (m + 2)) (level (m + 2))}
    (hX : X ∈ C.hom (m + 2) (m + 2)) (hi : i ∈ C.lower m) : X * i ∈ C.lower m := by
  induction hi using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [← Matrix.mul_assoc]
    exact Submodule.subset_span ⟨X * u, C.mul_mem (level_add_two_fst m).symm hX hu, v, hv, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx

theorem lower_mul_mem {m : ℕ} {X i : HomMat N (level (m + 2)) (level (m + 2))}
    (hX : X ∈ C.hom (m + 2) (m + 2)) (hi : i ∈ C.lower m) : i * X ∈ C.lower m := by
  induction hi using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    have e : u * vᴴ * X = u * (Xᴴ * v)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e]
    exact Submodule.subset_span ⟨u, hu, Xᴴ * v,
      C.mul_mem (level_add_two_fst m).symm (C.conjTranspose_mem rfl hX) hv, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

theorem IsMinProj.idem {r : ℕ} {p : HomMat N (level r) (level r)} (hp : C.IsMinProj r p) :
    p * p = p :=
  hp.2.1.isIdempotentElem.eq

theorem IsMinProj.star {r : ℕ} {p : HomMat N (level r) (level r)} (hp : C.IsMinProj r p) :
    pᴴ = p :=
  hp.2.1.isSelfAdjoint.star_eq

theorem IsMinProj.ne_zero {r : ℕ} {p : HomMat N (level r) (level r)} (hp : C.IsMinProj r p) :
    p ≠ 0 :=
  hp.2.2.1

theorem IsMinProj.eq_smul {r : ℕ} {p y : HomMat N (level r) (level r)} (hp : C.IsMinProj r p)
    (hy : y ∈ C.hom r r) (hpyp : p * y * p = y) : ∃ c : ℂ, y = c • p :=
  eq_smul_of_corner (fun _ h => C.conjTranspose_mem_homAlg h) hp.1 hp.2.1 hp.2.2 hy hpyp

theorem IsMinProj.sandwich {r : ℕ} {p y : HomMat N (level r) (level r)} (hp : C.IsMinProj r p)
    (hy : y ∈ C.hom r r) : ∃ c : ℂ, p * y * p = c • p :=
  hp.eq_smul (C.mul_mem rfl (C.mul_mem rfl hp.1 hy) hp.1) (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem, Matrix.mul_assoc _ p p, hp.idem])

theorem exists_smul_of_mul_eq {r : ℕ} {c x : HomMat N (level r) (level r)}
    (hc : C.IsMinProj r c) (hx : x ∈ C.hom r r) (hxc : x * c = x) (hx0 : x ≠ 0) :
    ∃ γ : ℂ, γ ≠ 0 ∧ xᴴ * x = γ • c :=
  exists_smul_of_corner (a := ⟨r, c, hc⟩) rfl (q := 1) ⟨hx, by rw [Matrix.one_mul, hxc]⟩ hx0

theorem mem_lower_of_linked {m : ℕ} {p : HomMat N (level (m + 2)) (level (m + 2))}
    (hp : C.IsMinProj (m + 2) p) {b : C.Node} (hb : b.1 = m) (h : C.Linked b ⟨m + 2, p, hp⟩) :
    p ∈ C.lower m := by
  obtain ⟨r, q, hq⟩ := b
  simp only at hb
  subst hb
  obtain ⟨-, x, hx, hx0⟩ := h
  have hpx : p * x = x := corner_left hp.idem hx.2
  have hxp : xᴴ * p = xᴴ := by
    have := congrArg conjTranspose hpx
    rwa [conjTranspose_mul, hp.star] at this
  obtain ⟨c, hc⟩ := hp.eq_smul (y := x * xᴴ)
    (C.mul_mem (level_add_two_fst r) hx.1 (C.conjTranspose_mem (level_add_two_fst r).symm hx.1))
    (by rw [← Matrix.mul_assoc p x, Matrix.mul_assoc, hpx, hxp])
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hx0 (self_mul_conjTranspose_eq_zero.1 hc)
  have e : p = c⁻¹ • (x * xᴴ) := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx.1, x, hx.1, rfl⟩)

theorem exists_linked_of_mul_ne_zero {m : ℕ} {p : HomMat N (level (m + 2)) (level (m + 2))}
    (hp : C.IsMinProj (m + 2) p) {u : HomMat N (level m) (level (m + 2))}
    (hu : u ∈ C.hom m (m + 2)) (h : p * u ≠ 0) :
    ∃ b : C.Node, b.1 = m ∧ C.Linked b ⟨m + 2, p, hp⟩ := by
  obtain ⟨P, hP⟩ := exists_decomposition_one (C := C) m
  have hsum : p * u = ∑ q ∈ P, p * u * q := by rw [← Matrix.mul_sum, hP.2.2, Matrix.mul_one]
  rw [hsum] at h
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hqq := (hP.1 q hq).2.1.isIdempotentElem.eq
  refine ⟨⟨m, q, hP.1 q hq⟩, rfl, (level_add_two_fst m).symm, p * u * q,
    ⟨C.mul_mem rfl (C.mul_mem (level_add_two_fst m).symm hp.1 hu) (hP.1 q hq).1, ?_⟩, hq0⟩
  show p * (p * u * q) * q = p * u * q
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem, Matrix.mul_assoc (p * u), hqq]

theorem exists_linked_add_two (hN : 0 < N) (a : C.Node) :
    ∃ b : C.Node, b.1 = a.1 + 2 ∧ C.Linked a b := by
  have hpar := (level_add_two_fst a.1).symm
  have hu : cup (N := N) a.1 * a.p ∈ C.hom a.1 (a.1 + 2) := C.mul_mem rfl (C.cup_mem a.1) a.mem
  have hu0 : cup (N := N) a.1 * a.p ≠ 0 := by
    intro h0
    apply a.ne_zero
    apply addStrand_eq_zero hN rfl
    have := congrArg (fun z => (cup (N := N) (a.1 + 1))ᴴ * addStrand a.1 (a.1 + 2) z) h0
    rwa [addStrand_mul rfl hpar, ← Matrix.mul_assoc, cup_zigzag_one, Matrix.one_mul,
      addStrand_zero, Matrix.mul_zero] at this
  obtain ⟨P, hP⟩ := exists_decomposition_one (C := C) (a.1 + 2)
  have hsum : cup (N := N) a.1 * a.p = ∑ q ∈ P, q * (cup (N := N) a.1 * a.p) := by
    rw [← Matrix.sum_mul, hP.2.2, Matrix.one_mul]
  rw [hsum] at hu0
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0
  have hqq := (hP.1 q hq).2.1.isIdempotentElem.eq
  refine ⟨⟨a.1 + 2, q, hP.1 q hq⟩, rfl, hpar, q * (cup (N := N) a.1 * a.p),
    ⟨C.mul_mem hpar (hP.1 q hq).1 hu, ?_⟩, hq0⟩
  show q * (q * (cup (N := N) a.1 * a.p)) * a.p = q * (cup (N := N) a.1 * a.p)
  rw [← Matrix.mul_assoc, hqq, Matrix.mul_assoc, Matrix.mul_assoc, a.idem]

theorem exists_linked_of_le (hN : 0 < N) (a : C.Node) (k : ℕ) :
    ∃ b : C.Node, b.1 = a.1 + 2 * k ∧ C.Linked a b := by
  induction k with
  | zero => exact ⟨a, rfl, Linked.refl a⟩
  | succ k ih =>
    obtain ⟨b, hb, hab⟩ := ih
    obtain ⟨c, hc, hbc⟩ := exists_linked_add_two hN b
    exact ⟨c, by omega, hab.trans hbc⟩

theorem depth_mod_two (a : C.Node) : C.depth (C.cls a) % 2 = a.1 % 2 := by
  rw [← rep_fst]
  exact level_fst_eq_iff.1 (linked_rep_iff.2 rfl).1

theorem mem_lower_of_depth_lt (hN : 0 < N) {m : ℕ} {p : HomMat N (level (m + 2)) (level (m + 2))}
    (hp : C.IsMinProj (m + 2) p) (hold : C.depth (C.cls ⟨m + 2, p, hp⟩) < m + 2) :
    p ∈ C.lower m := by
  have hpar := depth_mod_two (C := C) ⟨m + 2, p, hp⟩
  obtain ⟨b, hb, hlink⟩ := exists_linked_of_le hN (C.rep (C.cls ⟨m + 2, p, hp⟩))
    ((m - C.depth (C.cls ⟨m + 2, p, hp⟩)) / 2)
  rw [rep_fst] at hb
  exact mem_lower_of_linked hp (by simp only at hpar; omega)
    (hlink.symm.trans (linked_rep_iff.2 rfl))

theorem mul_eq_zero_of_new {m : ℕ} {p : HomMat N (level (m + 2)) (level (m + 2))}
    (hp : C.IsMinProj (m + 2) p) (hnew : C.depth (C.cls ⟨m + 2, p, hp⟩) = m + 2)
    {u : HomMat N (level m) (level (m + 2))} (hu : u ∈ C.hom m (m + 2)) : p * u = 0 := by
  by_contra h
  obtain ⟨b, hb, hl⟩ := exists_linked_of_mul_ne_zero hp hu h
  have := depth_le (C := C) (cls_eq_iff.2 hl)
  omega

theorem lower_eq_zero_of_new {m : ℕ} {p : HomMat N (level (m + 2)) (level (m + 2))}
    (hp : C.IsMinProj (m + 2) p) (hnew : C.depth (C.cls ⟨m + 2, p, hp⟩) = m + 2)
    {i : HomMat N (level (m + 2)) (level (m + 2))} (hi : i ∈ C.lower m) :
    p * i = 0 ∧ i * p = 0 := by
  induction hi using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    refine ⟨by rw [← Matrix.mul_assoc, mul_eq_zero_of_new hp hnew hu, Matrix.zero_mul], ?_⟩
    rw [Matrix.mul_assoc, ← hp.star, ← conjTranspose_mul, mul_eq_zero_of_new hp hnew hv,
      conjTranspose_zero, Matrix.mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    exact ⟨by rw [Matrix.mul_add, hx.1, hy.1, add_zero], by rw [Matrix.add_mul, hx.2, hy.2, add_zero]⟩
  | smul c x _ hx =>
    exact ⟨by rw [Matrix.mul_smul, hx.1, smul_zero], by rw [Matrix.smul_mul, hx.2, smul_zero]⟩

section Backward

variable {m : ℕ} (H : ∀ X ∈ C.hom (m + 2) (m + 2), X ∈ C.good m)
  {c : HomMat N (level (m + 2)) (level (m + 2))} (hc : C.IsMinProj (m + 2) c)
  (hnew : C.depth (C.cls ⟨m + 2, c, hc⟩) = m + 2)
include H hnew

omit H in
theorem lower_mul_new {i x : HomMat N (level (m + 2)) (level (m + 2))} (hi : i ∈ C.lower m)
    (hx : x ∈ C.hom (m + 2) (m + 2)) (hxc : x * c = x) : i * x = 0 := by
  rw [← hxc, ← Matrix.mul_assoc]
  exact (lower_eq_zero_of_new hc hnew (lower_mul_mem hx hi)).2

theorem exists_eq_addStrand_mul {x₀ x : HomMat N (level (m + 2)) (level (m + 2))}
    (hx₀ : x₀ ∈ C.hom (m + 2) (m + 2)) (hx₀c : x₀ * c = x₀) (hx₀0 : x₀ ≠ 0)
    (hx : x ∈ C.hom (m + 2) (m + 2)) (hxc : x * c = x) :
    ∃ s ∈ C.hom (m + 1) (m + 1), x = addStrand (m + 1) (m + 1) s * x₀ := by
  obtain ⟨γ, hγ, hγx⟩ := exists_smul_of_mul_eq hc hx₀ hx₀c hx₀0
  obtain ⟨i, hi, z, ⟨s, hs, rfl⟩, he⟩ := Submodule.mem_sup.1 (H _ (Submodule.smul_mem _ γ⁻¹
    (C.mul_mem rfl hx (C.conjTranspose_mem rfl hx₀))))
  refine ⟨s, hs, ?_⟩
  have h1 : γ⁻¹ • (x * x₀ᴴ) * x₀ = x := by
    rw [Matrix.smul_mul, Matrix.mul_assoc, hγx, Matrix.mul_smul, hxc, smul_smul,
      inv_mul_cancel₀ hγ, one_smul]
  rw [← h1, ← he, Matrix.add_mul, lower_mul_new hc hnew hi hx₀ hx₀c, zero_add]
  rfl

variable {p : HomMat N (level (m + 1)) (level (m + 1))} (hp : C.IsMinProj (m + 1) p)
include hp

omit H hnew in
theorem addStrand_idem' : addStrand (m + 1) (m + 1) p * addStrand (m + 1) (m + 1) p =
    addStrand (m + 1) (m + 1) p := by
  rw [← addStrand_mul rfl rfl, hp.idem]

theorem finrank_corner_le_one :
    Module.finrank ℂ (C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c) ≤ 1 := by
  by_cases h : ∃ x₀ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c, x₀ ≠ 0
  · obtain ⟨x₀, hx₀, hx₀0⟩ := h
    refine finrank_le_one ⟨x₀, hx₀⟩ fun x => ?_
    have hF := addStrand_idem' hp
    obtain ⟨s, hs, hxs⟩ := exists_eq_addStrand_mul H hc hnew hx₀.1 (corner_right hc.idem hx₀.2)
      hx₀0 x.2.1 (corner_right hc.idem x.2.2)
    obtain ⟨μ, hμ⟩ := hp.sandwich hs
    refine ⟨μ, Subtype.ext ?_⟩
    show μ • x₀ = x.1
    calc μ • x₀ = addStrand (m + 1) (m + 1) (μ • p) * x₀ := by
          rw [addStrand_smul, Matrix.smul_mul, corner_left hF hx₀.2]
      _ = addStrand (m + 1) (m + 1) p * (addStrand (m + 1) (m + 1) s *
          (addStrand (m + 1) (m + 1) p * x₀)) := by
          rw [← hμ, addStrand_mul rfl rfl, addStrand_mul rfl rfl, Matrix.mul_assoc,
            Matrix.mul_assoc]
      _ = x.1 := by rw [corner_left hF hx₀.2, ← hxs, corner_left hF x.2.2]
  · push Not at h
    rw [(Submodule.eq_bot_iff _).2 h, finrank_bot]
    exact zero_le_one

theorem linked_of_corner {p' : HomMat N (level (m + 1)) (level (m + 1))}
    (hp' : C.IsMinProj (m + 1) p') {x₀ x₁ : HomMat N (level (m + 2)) (level (m + 2))}
    (hx₀ : x₀ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c) (hx₀0 : x₀ ≠ 0)
    (hx₁ : x₁ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p') c) (hx₁0 : x₁ ≠ 0) :
    C.Linked ⟨m + 1, p, hp⟩ ⟨m + 1, p', hp'⟩ := by
  obtain ⟨s, hs, hxs⟩ := exists_eq_addStrand_mul H hc hnew hx₀.1 (corner_right hc.idem hx₀.2)
    hx₀0 hx₁.1 (corner_right hc.idem hx₁.2)
  refine ⟨rfl, p' * s * p, ⟨C.mul_mem rfl (C.mul_mem rfl hp'.1 hs) hp.1, ?_⟩, fun h0 => hx₁0 ?_⟩
  · show p' * (p' * s * p) * p = p' * s * p
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp'.idem, Matrix.mul_assoc _ p p, hp.idem]
  · rw [← corner_left (addStrand_idem' hp') hx₁.2, hxs, ← corner_left (addStrand_idem' hp) hx₀.2]
    simp only [← Matrix.mul_assoc]
    rw [← addStrand_mul rfl rfl, ← addStrand_mul rfl rfl, h0, addStrand_zero, Matrix.zero_mul]

theorem exists_sub_mem_lower {x₀ : HomMat N (level (m + 2)) (level (m + 2))}
    (hx₀ : x₀ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c) (hx₀0 : x₀ ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ x₀ * x₀ᴴ - μ • addStrand (m + 1) (m + 1) p ∈ C.lower m := by
  have hF := addStrand_idem' hp
  have hFp := corner_left hF hx₀.2
  have hx₀c := corner_right hc.idem hx₀.2
  have hFs : (addStrand (m + 1) (m + 1) p)ᴴ = addStrand (m + 1) (m + 1) p := by
    rw [← addStrand_conjTranspose rfl, hp.star]
  have hxF : x₀ᴴ * addStrand (m + 1) (m + 1) p = x₀ᴴ := by
    rw [← hFs, ← conjTranspose_mul, hFp]
  obtain ⟨γ, hγ, hγx⟩ := exists_smul_of_mul_eq hc hx₀.1 hx₀c hx₀0
  obtain ⟨i, hi, z, ⟨s, hs, rfl⟩, he⟩ :=
    Submodule.mem_sup.1 (H _ (C.mul_mem rfl hx₀.1 (C.conjTranspose_mem rfl hx₀.1)))
  obtain ⟨μ, hμ⟩ := hp.sandwich hs
  have hFmem : addStrand (m + 1) (m + 1) p ∈ C.hom (m + 2) (m + 2) := C.addStrand_mem rfl hp.1
  have hsplit : x₀ * x₀ᴴ = addStrand (m + 1) (m + 1) p * i * addStrand (m + 1) (m + 1) p +
      μ • addStrand (m + 1) (m + 1) p := by
    have e : x₀ * x₀ᴴ = addStrand (m + 1) (m + 1) p * (x₀ * x₀ᴴ) * addStrand (m + 1) (m + 1) p := by
      rw [← Matrix.mul_assoc, hFp, Matrix.mul_assoc, hxF]
    rw [e, ← he, Matrix.mul_add, Matrix.add_mul, ← addStrand_smul, ← hμ, addStrand_mul rfl rfl,
      addStrand_mul rfl rfl]
    rfl
  have hi' : addStrand (m + 1) (m + 1) p * i * addStrand (m + 1) (m + 1) p ∈ C.lower m :=
    lower_mul_mem hFmem (mul_mem_lower hFmem hi)
  refine ⟨μ, fun hμ0 => hx₀0 ?_, by rw [hsplit, add_sub_cancel_right]; exact hi'⟩
  have h1 : x₀ * x₀ᴴ * x₀ = γ • x₀ := by rw [Matrix.mul_assoc, hγx, Matrix.mul_smul, hx₀c]
  rw [hsplit, hμ0, zero_smul, add_zero, lower_mul_new hc hnew hi' hx₀.1 hx₀c] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left hγ

end Backward

theorem linked_of_corner_corner {m : ℕ} (H : ∀ X ∈ C.hom (m + 2) (m + 2), X ∈ C.good m)
    {c c' : HomMat N (level (m + 2)) (level (m + 2))} (hc : C.IsMinProj (m + 2) c)
    (hnew : C.depth (C.cls ⟨m + 2, c, hc⟩) = m + 2) (hc' : C.IsMinProj (m + 2) c')
    (hnew' : C.depth (C.cls ⟨m + 2, c', hc'⟩) = m + 2)
    {p : HomMat N (level (m + 1)) (level (m + 1))} (hp : C.IsMinProj (m + 1) p)
    {x₀ x₁ : HomMat N (level (m + 2)) (level (m + 2))}
    (hx₀ : x₀ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c) (hx₀0 : x₀ ≠ 0)
    (hx₁ : x₁ ∈ C.corner (m + 2) (m + 2) (addStrand (m + 1) (m + 1) p) c') (hx₁0 : x₁ ≠ 0) :
    C.Linked ⟨m + 2, c, hc⟩ ⟨m + 2, c', hc'⟩ := by
  have hx₀c := corner_right hc.idem hx₀.2
  have hx₁c := corner_right hc'.idem hx₁.2
  have hFp := corner_left (addStrand_idem' hp) hx₀.2
  refine ⟨rfl, x₁ᴴ * x₀, ⟨C.mul_mem rfl (C.conjTranspose_mem rfl hx₁.1) hx₀.1, ?_⟩, fun h0 => ?_⟩
  · show c' * (x₁ᴴ * x₀) * c = x₁ᴴ * x₀
    rw [← Matrix.mul_assoc, ← hc'.star, ← conjTranspose_mul, hx₁c, Matrix.mul_assoc, hx₀c]
  obtain ⟨γ, hγ, hγx⟩ := exists_smul_of_mul_eq hc hx₀.1 hx₀c hx₀0
  obtain ⟨μ, hμ, hμi⟩ := exists_sub_mem_lower H hc' hnew' hp hx₁ hx₁0
  have key : x₀ᴴ * (x₁ * x₁ᴴ) * x₀ = (μ * γ) • c := by
    have e : x₁ * x₁ᴴ = (x₁ * x₁ᴴ - μ • addStrand (m + 1) (m + 1) p) +
        μ • addStrand (m + 1) (m + 1) p := by rw [sub_add_cancel]
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc x₀ᴴ,
      lower_mul_new hc hnew hμi hx₀.1 hx₀c, Matrix.mul_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hFp, hγx, smul_smul]
  have hz : x₀ᴴ * (x₁ * x₁ᴴ) * x₀ = (x₁ᴴ * x₀)ᴴ * (x₁ᴴ * x₀) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hz, h0, Matrix.mul_zero] at key
  exact hc.ne_zero ((smul_eq_zero.1 key.symm).resolve_left (mul_ne_zero hμ hγ))

theorem exists_ne_zero_of_homDim {a : C.Node} {s : ℕ} {e : HomMat N (level s) (level s)}
    (h : C.homDim a s e ≠ 0) : ∃ x ∈ C.corner a.1 s e a.p, x ≠ 0 := by
  unfold homDim at h
  split_ifs at h
  · by_contra hx
    push Not at hx
    rw [(Submodule.eq_bot_iff _).2 hx, finrank_bot] at h
    exact h rfl
  · exact absurd rfl h

theorem isStable_of_good {m : ℕ} (H : ∀ X ∈ C.hom (m + 2) (m + 2), X ∈ C.good m) :
    C.principalGraph.IsStable (m + 1) := by
  have hle : ∀ a b : C.Node, a.1 = m + 1 → b.1 = m + 2 → C.depth (C.cls b) = m + 2 →
      C.homDim b (a.1 + 1) (addStrand a.1 a.1 a.p) ≤ 1 := by
    rintro ⟨r, p, hp⟩ ⟨r', c, hc⟩ ha hb hnew
    simp only at ha hb
    subst ha hb
    unfold homDim
    rw [ite_eq_left rfl]
    exact finrank_corner_le_one H hc hnew hp
  have hpar : ∀ a a' b : C.Node, a.1 = m + 1 → a'.1 = m + 1 → b.1 = m + 2 →
      C.depth (C.cls b) = m + 2 → C.homDim b (a.1 + 1) (addStrand a.1 a.1 a.p) ≠ 0 →
      C.homDim b (a'.1 + 1) (addStrand a'.1 a'.1 a'.p) ≠ 0 → C.Linked a a' := by
    rintro ⟨r, p, hp⟩ ⟨r', p', hp'⟩ ⟨r'', c, hc⟩ ha ha' hb hnew h h'
    simp only at ha ha' hb
    subst ha ha' hb
    obtain ⟨x₀, hx₀, hx₀0⟩ := exists_ne_zero_of_homDim h
    obtain ⟨x₁, hx₁, hx₁0⟩ := exists_ne_zero_of_homDim h'
    exact linked_of_corner H hc hnew hp hp' hx₀ hx₀0 hx₁ hx₁0
  have hchild : ∀ a b b' : C.Node, a.1 = m + 1 → b.1 = m + 2 → b'.1 = m + 2 →
      C.depth (C.cls b) = m + 2 → C.depth (C.cls b') = m + 2 →
      C.homDim b (a.1 + 1) (addStrand a.1 a.1 a.p) ≠ 0 →
      C.homDim b' (a.1 + 1) (addStrand a.1 a.1 a.p) ≠ 0 → C.Linked b b' := by
    rintro ⟨r, p, hp⟩ ⟨r', c, hc⟩ ⟨r'', c', hc'⟩ ha hb hb' hnew hnew' h h'
    simp only at ha hb hb'
    subst ha hb hb'
    obtain ⟨x₀, hx₀, hx₀0⟩ := exists_ne_zero_of_homDim h
    obtain ⟨x₁, hx₁, hx₁0⟩ := exists_ne_zero_of_homDim h'
    exact linked_of_corner_corner H hc hnew hc' hnew' hp hx₀ hx₀0 hx₁ hx₁0
  have hrep : ∀ {u : C.V} {d : ℕ}, C.depth u = d → (C.rep u).1 = d := fun h => (rep_fst _).trans h
  have hcls : ∀ {u : C.V} {d : ℕ}, C.depth u = d → C.depth (C.cls (C.rep u)) = d := fun h => by
    rw [cls_rep]; exact h
  intro v w hv hw hvw
  change C.depth v = m + 1 at hv
  change C.depth w = m + 2 at hw
  change C.edgeNum v w ≠ 0 at hvw
  refine ⟨?_, fun w' hw' hvw' => ?_, fun v' hv' hv'w => ?_⟩
  · have := hle (C.rep v) (C.rep w) (hrep hv) (hrep hw) (hcls hw)
    change C.edgeNum v w = 1
    unfold edgeNum at hvw ⊢
    omega
  · have hl := hchild (C.rep v) (C.rep w) (C.rep w') (hrep hv) (hrep hw) (hrep hw') (hcls hw)
      (hcls hw') hvw hvw'
    rw [← cls_rep w', ← cls_rep w]
    exact (cls_eq_iff.2 hl).symm
  · have hl := hpar (C.rep v) (C.rep v') (C.rep w) (hrep hv) (hrep hv') (hrep hw) (hcls hw) hvw hv'w
    rw [← cls_rep v', ← cls_rep v]
    exact (cls_eq_iff.2 hl).symm

open scoped Classical in
theorem edgeNum_eq_card {m : ℕ} {p : HomMat N (level (m + 1)) (level (m + 1))}
    (hp : C.IsMinProj (m + 1) p) {D : Finset (HomMat N (level (m + 2)) (level (m + 2)))}
    (hD : IsDecomposition (C.homAlg (m + 2)) D (addStrand (m + 1) (m + 1) p)) (w : C.V) :
    C.edgeNum (C.cls ⟨m + 1, p, hp⟩) w =
      ∑ e ∈ D.attach, if C.Linked (C.rep w) (C.nodeOf hD e) then 1 else 0 :=
  (edgeNum_eq (a := ⟨m + 1, p, hp⟩) rfl w).trans (homDim_eq_card hD (C.rep w))

theorem edgeNum_ne_zero_of_mem {m : ℕ} {p : HomMat N (level (m + 1)) (level (m + 1))}
    (hp : C.IsMinProj (m + 1) p) {D : Finset (HomMat N (level (m + 2)) (level (m + 2)))}
    (hD : IsDecomposition (C.homAlg (m + 2)) D (addStrand (m + 1) (m + 1) p)) {e} (he : e ∈ D) :
    C.edgeNum (C.cls ⟨m + 1, p, hp⟩) (C.cls ⟨m + 2, e, hD.1 e he⟩) ≠ 0 := by
  classical
  rw [edgeNum_eq_card hp hD]
  intro h
  have := (Finset.sum_eq_zero_iff.1 h) ⟨e, he⟩ (Finset.mem_attach _ _)
  exact one_ne_zero ((ite_eq_left (show C.Linked (C.rep (C.cls ⟨m + 2, e, hD.1 e he⟩))
    (C.nodeOf hD ⟨e, he⟩) from linked_rep_iff.2 rfl)).symm.trans this)

theorem eq_of_edgeNum_eq_one {m : ℕ} {p : HomMat N (level (m + 1)) (level (m + 1))}
    (hp : C.IsMinProj (m + 1) p) {D : Finset (HomMat N (level (m + 2)) (level (m + 2)))}
    (hD : IsDecomposition (C.homAlg (m + 2)) D (addStrand (m + 1) (m + 1) p)) {w : C.V}
    (h1 : C.edgeNum (C.cls ⟨m + 1, p, hp⟩) w = 1) {e e'} (he : e ∈ D) (he' : e' ∈ D)
    (hw : C.cls ⟨m + 2, e, hD.1 e he⟩ = w) (hw' : C.cls ⟨m + 2, e', hD.1 e' he'⟩ = w) : e = e' := by
  classical
  by_contra hne
  rw [edgeNum_eq_card hp hD] at h1
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun x => if C.Linked (C.rep w) (C.nodeOf hD x) then 1 else 0)
    (fun x _ => Finset.mem_attach D x) (s := {⟨e, he⟩, ⟨e', he'⟩}) (t := D.attach)
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (fun h => hne (congrArg Subtype.val h)),
    ite_eq_left (show C.Linked (C.rep w) (C.nodeOf hD ⟨e, he⟩) from linked_rep_iff.2 hw),
    ite_eq_left (show C.Linked (C.rep w) (C.nodeOf hD ⟨e', he'⟩) from linked_rep_iff.2 hw')] at hsub
  omega

theorem mem_good_of_term (hN : 0 < N) {m : ℕ} (hst : C.principalGraph.IsStable (m + 1))
    {p p' : HomMat N (level (m + 1)) (level (m + 1))} (hp : C.IsMinProj (m + 1) p)
    (hp' : C.IsMinProj (m + 1) p') {D D' : Finset (HomMat N (level (m + 2)) (level (m + 2)))}
    (hD : IsDecomposition (C.homAlg (m + 2)) D (addStrand (m + 1) (m + 1) p))
    (hD' : IsDecomposition (C.homAlg (m + 2)) D' (addStrand (m + 1) (m + 1) p'))
    {e e' : HomMat N (level (m + 2)) (level (m + 2))} (he : e ∈ D) (he' : e' ∈ D')
    {X : HomMat N (level (m + 2)) (level (m + 2))} (hX : X ∈ C.hom (m + 2) (m + 2)) :
    e' * X * e ∈ C.good m := by
  have hem : C.IsMinProj (m + 2) e := hD.1 e he
  have hem' : C.IsMinProj (m + 2) e' := hD'.1 e' he'
  have hlow : ∀ {Y}, Y ∈ C.lower m → Y ∈ C.good m := fun h => Submodule.mem_sup_left h
  have hdep : ∀ {f} (hf : C.IsMinProj (m + 2) f), C.depth (C.cls ⟨m + 2, f, hf⟩) < m + 2 ∨
      C.depth (C.cls ⟨m + 2, f, hf⟩) = m + 2 := fun _ => (depth_le rfl).lt_or_eq
  rcases hdep hem with hold | hnew
  · exact hlow (mul_mem_lower (C.mul_mem rfl hem'.1 hX) (mem_lower_of_depth_lt hN hem hold))
  rcases hdep hem' with hold' | hnew'
  · rw [Matrix.mul_assoc]
    exact hlow (lower_mul_mem (C.mul_mem rfl hX hem.1) (mem_lower_of_depth_lt hN hem' hold'))
  by_cases h0 : e' * X * e = 0
  · rw [h0]
    exact zero_mem _
  have hcorner : ∀ {Y}, Y ∈ C.hom (m + 2) (m + 2) → e' * Y * e ∈ C.corner (m + 2) (m + 2) e' e :=
    fun hY => ⟨C.mul_mem rfl (C.mul_mem rfl hem'.1 hY) hem.1, by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hem'.idem, Matrix.mul_assoc _ e e, hem.idem]⟩
  have hlink : C.Linked ⟨m + 2, e, hem⟩ ⟨m + 2, e', hem'⟩ := ⟨rfl, _, hcorner hX, h0⟩
  have hww : C.cls ⟨m + 2, e', hem'⟩ = C.cls ⟨m + 2, e, hem⟩ := (cls_eq_iff.2 hlink).symm
  have hvw := edgeNum_ne_zero_of_mem hp hD he
  have hv'w := edgeNum_ne_zero_of_mem hp' hD' he'
  rw [hww] at hv'w
  have hdv : ∀ {q : HomMat N (level (m + 1)) (level (m + 1))} (hq : C.IsMinProj (m + 1) q),
      C.edgeNum (C.cls ⟨m + 1, q, hq⟩) (C.cls ⟨m + 2, e, hem⟩) ≠ 0 →
      C.depth (C.cls ⟨m + 1, q, hq⟩) = m + 1 := fun {q} hq h => by
    have h1 := depth_step _ _ h
    have h2 : C.depth (C.cls ⟨m + 1, q, hq⟩) ≤ m + 1 := depth_le rfl
    omega
  have stab := hst _ _ (hdv hp hvw) hnew hvw
  have stab' := hst _ _ (hdv hp' hv'w) hnew hv'w
  obtain ⟨-, t, ht, ht0⟩ := cls_eq_iff.1 (stab.2.2 _ (hdv hp' hv'w) hv'w).symm
  have huniq : ∀ f (hf : f ∈ D), C.depth (C.cls ⟨m + 2, f, hD.1 f hf⟩) = m + 2 → f = e :=
    fun f hf hfn => eq_of_edgeNum_eq_one hp hD stab.1 hf he
      (stab.2.1 _ hfn (edgeNum_ne_zero_of_mem hp hD hf)) rfl
  have huniq' : ∀ f (hf : f ∈ D'), C.depth (C.cls ⟨m + 2, f, hD'.1 f hf⟩) = m + 2 → f = e' :=
    fun f hf hfn => eq_of_edgeNum_eq_one hp' hD' stab'.1 hf he'
      (stab'.2.1 _ hfn (edgeNum_ne_zero_of_mem hp' hD' hf)) hww
  set F := addStrand (m + 1) (m + 1) t with hF
  have hFmem : F ∈ C.hom (m + 2) (m + 2) := C.addStrand_mem rfl ht.1
  have hsplit : F = ∑ f' ∈ D', ∑ f ∈ D, f' * F * f := by
    calc F = addStrand (m + 1) (m + 1) p' * F * addStrand (m + 1) (m + 1) p := by
          rw [hF, ← addStrand_mul rfl rfl, ← addStrand_mul rfl rfl, ht.2]
      _ = _ := by
          rw [← hD.2.2, ← hD'.2.2]
          simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm
  have hrest : (∑ f ∈ D.erase e, e' * F * f) + ∑ f' ∈ D'.erase e', ∑ f ∈ D, f' * F * f ∈
      C.lower m := by
    refine add_mem (Submodule.sum_mem _ fun f hf => ?_) (Submodule.sum_mem _ fun f' hf' => ?_)
    · obtain ⟨hfe, hfD⟩ := Finset.mem_erase.1 hf
      rcases hdep (hD.1 f hfD) with hold | hfn
      · exact mul_mem_lower (C.mul_mem rfl hem'.1 hFmem) (mem_lower_of_depth_lt hN _ hold)
      · exact absurd (huniq f hfD hfn) hfe
    · obtain ⟨hfe, hfD⟩ := Finset.mem_erase.1 hf'
      rcases hdep (hD'.1 f' hfD) with hold | hfn
      · refine Submodule.sum_mem _ fun f hf => ?_
        rw [Matrix.mul_assoc]
        exact lower_mul_mem (C.mul_mem rfl hFmem (hD.1 f hf).1) (mem_lower_of_depth_lt hN _ hold)
      · exact absurd (huniq' f' hfD hfn) hfe
  have hdec : F = e' * F * e + ((∑ f ∈ D.erase e, e' * F * f) +
      ∑ f' ∈ D'.erase e', ∑ f ∈ D, f' * F * f) := by
    calc F = ∑ f' ∈ D', ∑ f ∈ D, f' * F * f := hsplit
      _ = _ := by rw [← Finset.add_sum_erase D' _ he', ← Finset.add_sum_erase D _ he, add_assoc]
  have key := eq_sub_of_add_eq hdec.symm
  have hne : e' * F * e ≠ 0 := by
    intro hz
    have hFl : F ∈ C.lower m := by
      rw [key, sub_eq_zero] at hz
      rw [hz]
      exact hrest
    obtain ⟨γ, hγ, hγt⟩ := exists_smul_of_corner (a := ⟨m + 1, p, hp⟩) rfl ht ht0
    have hFp : addStrand (m + 1) (m + 1) p ∈ C.lower m := by
      have h2 : Fᴴ * F = γ • addStrand (m + 1) (m + 1) p := by
        rw [hF, ← addStrand_conjTranspose rfl, ← addStrand_mul rfl rfl, hγt, addStrand_smul]
      have h3 := mul_mem_lower (C.conjTranspose_mem rfl hFmem) hFl
      rw [h2] at h3
      have h4 := Submodule.smul_mem _ γ⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hγ, one_smul] at h4
    apply hem.ne_zero
    rw [← hD.mul_self he]
    exact (lower_eq_zero_of_new hem hnew hFp).1
  have h1 : Module.finrank ℂ (C.corner (m + 2) (m + 2) e' e) = 1 := by
    have := homDim_node (C := C) ⟨m + 2, e, hem⟩ ⟨m + 2, e', hem'⟩
    rw [ite_eq_left hlink] at this
    unfold homDim at this
    rwa [ite_eq_left rfl] at this
  obtain ⟨μ, hμ⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨e' * F * e, hcorner hFmem⟩ :
    C.corner (m + 2) (m + 2) e' e) (fun h => hne (congrArg Subtype.val h))).1 h1
    ⟨e' * X * e, hcorner hX⟩
  have hμ' : μ • (e' * F * e) = e' * X * e := congrArg Subtype.val hμ
  rw [← hμ', key]
  exact Submodule.smul_mem _ μ (sub_mem (Submodule.mem_sup_right ⟨t, ht.1, rfl⟩) (hlow hrest))

theorem mem_good_of_pair (hN : 0 < N) {m : ℕ} (hst : C.principalGraph.IsStable (m + 1))
    {p p' : HomMat N (level (m + 1)) (level (m + 1))} (hp : C.IsMinProj (m + 1) p)
    (hp' : C.IsMinProj (m + 1) p') {X : HomMat N (level (m + 2)) (level (m + 2))}
    (hX : X ∈ C.hom (m + 2) (m + 2)) :
    addStrand (m + 1) (m + 1) p' * X * addStrand (m + 1) (m + 1) p ∈ C.good m := by
  obtain ⟨D, hD⟩ := exists_decomposition (S := C.homAlg (m + 2)) (C.addStrand_mem rfl hp.1)
    (isStarProjection_addStrand hp.2.1)
  obtain ⟨D', hD'⟩ := exists_decomposition (S := C.homAlg (m + 2)) (C.addStrand_mem rfl hp'.1)
    (isStarProjection_addStrand hp'.2.1)
  rw [← hD.2.2, ← hD'.2.2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Submodule.sum_mem _ fun e he => Submodule.sum_mem _ fun e' he' =>
    mem_good_of_term hN hst hp hp' hD hD' he he' hX

theorem good_of_isStable (hN : 0 < N) {m : ℕ} (hst : C.principalGraph.IsStable (m + 1))
    {X : HomMat N (level (m + 2)) (level (m + 2))} (hX : X ∈ C.hom (m + 2) (m + 2)) :
    X ∈ C.good m := by
  obtain ⟨P, hP⟩ := exists_decomposition_one (C := C) (m + 1)
  have hone : (1 : HomMat N (level (m + 2)) (level (m + 2))) =
      ∑ p ∈ P, addStrand (m + 1) (m + 1) p := by
    rw [← addStrand_sum, hP.2.2, addStrand_one]
  have hX' : X = ∑ p' ∈ P, ∑ p ∈ P,
      addStrand (m + 1) (m + 1) p' * X * addStrand (m + 1) (m + 1) p := by
    calc X = 1 * X * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
        rw [hone]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
  rw [hX']
  exact Submodule.sum_mem _ fun p' hp' => Submodule.sum_mem _ fun p hp =>
    mem_good_of_pair hN hst (hP.1 p hp) (hP.1 p' hp') hX

theorem pullDown {k : ℕ} {u : HomMat N (level k) (level (k + 2))} (hu : u ∈ C.hom k (k + 2)) :
    (cup (k + 1))ᴴ * addStrand k (k + 2) u ∈ C.hom (k + 1) (k + 1) ∧
      addStrand (k + 1) (k + 1) ((cup (k + 1))ᴴ * addStrand k (k + 2) u) * cup k = u := by
  have h1 : (level (k + 1)).1 = (level (k + 3)).1 := (level_add_two_fst (k + 1)).symm
  have h2 : (level k).1 = (level (k + 2)).1 := (level_add_two_fst k).symm
  refine ⟨C.mul_mem h1 (C.conjTranspose_mem h1 (C.cup_mem (k + 1))) (C.addStrand_mem h2 hu), ?_⟩
  have e1 : addStrand (k + 1) (k + 1) ((cup (N := N) (k + 1))ᴴ * addStrand k (k + 2) u) =
      addStrand (k + 3) (k + 1) (cup (N := N) (k + 1))ᴴ *
        addStrand (k + 1) (k + 3) (addStrand k (k + 2) u) :=
    addStrand_mul h1 h1.symm _ _
  have e2 : addStrand (k + 1) (k + 3) (addStrand k (k + 2) u) * cup k = cup (k + 2) * u :=
    naturality_cup h2 fun h => C.diagLast hu h
  have hz : addStrand (k + 3) (k + 1) (cup (N := N) (k + 1))ᴴ * cup (N := N) (k + 2) = 1 :=
    cup_zigzag_two (N := N) (k + 1)
  rw [e1, Matrix.mul_assoc, e2, ← Matrix.mul_assoc, hz, Matrix.one_mul]

theorem finrank_hom_succ {a b : ℕ} (h : (level (a + 1)).1 = (level b).1) :
    Module.finrank ℂ (C.hom a (b + 1)) = Module.finrank ℂ (C.hom (a + 1) b) := by
  have := C.finrank_corner_reciprocity h (C.one_mem a) (C.one_mem b)
  rw [addStrand_one, addStrand_one, corner_one_one, corner_one_one] at this
  exact this.symm

theorem finrank_hom_bend (i k : ℕ) :
    Module.finrank ℂ (C.hom i (i + 2 * k)) = Module.finrank ℂ (C.hom (i + k) (i + k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have h := finrank_hom_succ (C := C) (a := i) (b := i + 2 * k + 1) (level_fst_eq_iff.2 (by omega))
    have e := ih (i + 1)
    calc Module.finrank ℂ (C.hom i (i + 2 * (k + 1)))
        = Module.finrank ℂ (C.hom i (i + 2 * k + 1 + 1)) := rfl
      _ = Module.finrank ℂ (C.hom (i + 1) (i + 2 * k + 1)) := h
      _ = Module.finrank ℂ (C.hom (i + 1) (i + 1 + 2 * k)) := by
          rw [show i + 2 * k + 1 = i + 1 + 2 * k by omega]
      _ = Module.finrank ℂ (C.hom (i + 1 + k) (i + 1 + k)) := e
      _ = Module.finrank ℂ (C.hom (i + (k + 1)) (i + (k + 1))) := by
          rw [show i + 1 + k = i + (k + 1) by omega]

theorem walks_eq_finrank (j : ℕ) :
    C.principalGraph.walks (2 * j) C.principalGraph.root C.principalGraph.root =
      Module.finrank ℂ (C.hom j j) := by
  rw [walks_root_root]
  have := finrank_hom_bend (C := C) 0 j
  rw [Nat.zero_add, Nat.zero_add] at this
  exact this

end Category

end MaxQSub.General
