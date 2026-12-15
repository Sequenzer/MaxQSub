import MaxQSub.General.Cited.PrincipalGraph.Hom
import MaxQSub.General.Cited.PrincipalGraph.Simple
import MaxQSub.General.Cited.PrincipalGraph.Rooted
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace MaxQSub.General

open Matrix

open scoped ComplexOrder

variable {N : ℕ} {A : Type*} [CStarAlgebra A]

theorem corner_left {m n : Type*} [Fintype m] [Fintype n] {q : Matrix m m ℂ} {x : Matrix m n ℂ}
    {p : Matrix n n ℂ} (hq : q * q = q) (h : q * x * p = x) : q * x = x := by
  rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq]

theorem corner_right {m n : Type*} [Fintype m] [Fintype n] {q : Matrix m m ℂ} {x : Matrix m n ℂ}
    {p : Matrix n n ℂ} (hp : p * p = p) (h : q * x * p = x) : x * p = x := by
  rw [← h, Matrix.mul_assoc, hp]

theorem finrank_eq_of_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (V : Submodule ℂ (Matrix m n ℂ)) (W : Submodule ℂ (Matrix n m ℂ))
    (hV : ∀ x ∈ V, xᴴ ∈ W) (hW : ∀ y ∈ W, yᴴ ∈ V) :
    Module.finrank ℂ V = Module.finrank ℂ W := by
  let e : V ≃ₗ[ℝ] W :=
    { toFun x := ⟨x.1ᴴ, hV x.1 x.2⟩
      invFun y := ⟨y.1ᴴ, hW y.1 y.2⟩
      map_add' x y := Subtype.ext (conjTranspose_add x.1 y.1)
      map_smul' c x := Subtype.ext (by
        show (c • x.1)ᴴ = c • x.1ᴴ
        rw [conjTranspose_smul, star_trivial])
      left_inv x := Subtype.ext (conjTranspose_conjTranspose x.1)
      right_inv y := Subtype.ext (conjTranspose_conjTranspose y.1) }
  have hV' := Module.finrank_mul_finrank ℝ ℂ V
  have hW' := Module.finrank_mul_finrank ℝ ℂ W
  rw [e.finrank_eq, ← hW', Complex.finrank_real_complex] at hV'
  omega

namespace Category

variable (C : Category N)

def homAlg (r : ℕ) : Subalgebra ℂ (HomMat N (level r) (level r)) where
  carrier := (C.hom r r : Set (HomMat N (level r) (level r)))
  mul_mem' hT hS := C.mul_mem rfl hT hS
  add_mem' hT hS := (C.hom r r).add_mem hT hS
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (C.one_mem r)

theorem conjTranspose_mem_homAlg {r : ℕ} {T : HomMat N (level r) (level r)} (hT : T ∈ C.homAlg r) :
    Tᴴ ∈ C.homAlg r :=
  C.conjTranspose_mem rfl hT

def IsMinProj (r : ℕ) (p : HomMat N (level r) (level r)) : Prop :=
  p ∈ C.hom r r ∧ IsStarProjection p ∧ IsMinimalIn (C.homAlg r) p

abbrev Node := Σ r : ℕ, {p : HomMat N (level r) (level r) // C.IsMinProj r p}

variable {C}

abbrev Node.p (a : C.Node) : HomMat N (level a.1) (level a.1) := a.2.1

theorem Node.mem (a : C.Node) : a.p ∈ C.hom a.1 a.1 := a.2.2.1

theorem Node.idem (a : C.Node) : a.p * a.p = a.p := a.2.2.2.1.isIdempotentElem.eq

theorem Node.star (a : C.Node) : a.pᴴ = a.p := a.2.2.2.1.isSelfAdjoint.star_eq

theorem Node.ne_zero (a : C.Node) : a.p ≠ 0 := a.2.2.2.2.1

variable (C)

def Linked (a b : C.Node) : Prop :=
  (level a.1).1 = (level b.1).1 ∧ ∃ x ∈ C.corner a.1 b.1 b.p a.p, x ≠ 0

variable {C}

theorem exists_smul_of_corner {a : C.Node} {s : ℕ} (h : (level a.1).1 = (level s).1)
    {q : HomMat N (level s) (level s)} {x : HomMat N (level a.1) (level s)}
    (hx : x ∈ C.corner a.1 s q a.p)
    (hx0 : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ xᴴ * x = c • a.p := by
  have hxp : x * a.p = x := corner_right a.idem hx.2
  have hcorner : a.p * (xᴴ * x) * a.p = xᴴ * x := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hxp, ← Matrix.mul_assoc, ← a.star,
      ← conjTranspose_mul, hxp]
  obtain ⟨c, hc⟩ := eq_smul_of_corner (fun _ h => C.conjTranspose_mem_homAlg h) a.mem
    a.2.2.2.1 a.2.2.2.2 (C.mul_mem h (C.conjTranspose_mem h hx.1) hx.1) hcorner
  refine ⟨c, fun hc0 => hx0 ?_, hc⟩
  rw [hc0, zero_smul] at hc
  exact conjTranspose_mul_self_eq_zero.1 hc

theorem conjTranspose_mem_corner {a b : ℕ} (h : (level a).1 = (level b).1)
    {q : HomMat N (level b) (level b)} {p : HomMat N (level a) (level a)} (hq : qᴴ = q) (hp : pᴴ = p)
    {x : HomMat N (level a) (level b)} (hx : x ∈ C.corner a b q p) : xᴴ ∈ C.corner b a p q := by
  refine ⟨C.conjTranspose_mem h hx.1, ?_⟩
  conv_rhs => rw [← hx.2]
  rw [conjTranspose_mul, conjTranspose_mul, hq, hp, Matrix.mul_assoc]

theorem Linked.symm {a b : C.Node} (h : C.Linked a b) : C.Linked b a := by
  obtain ⟨hpar, x, hx, hx0⟩ := h
  exact ⟨hpar.symm, xᴴ, conjTranspose_mem_corner hpar b.star a.star hx,
    fun h0 => hx0 (by rw [← conjTranspose_conjTranspose x, h0, conjTranspose_zero])⟩

theorem Linked.trans {a b c : C.Node} (hab : C.Linked a b) (hbc : C.Linked b c) :
    C.Linked a c := by
  obtain ⟨hpar, x, hx, hx0⟩ := hab
  obtain ⟨hpar', y, hy, hy0⟩ := hbc
  have hxt := conjTranspose_mem_corner hpar b.star a.star hx
  obtain ⟨γ, hγ, hγx⟩ := exists_smul_of_corner hpar.symm hxt
    (fun h0 => hx0 (by rw [← conjTranspose_conjTranspose x, h0, conjTranspose_zero]))
  rw [conjTranspose_conjTranspose] at hγx
  have hyb : y * b.p = y := corner_right b.idem hy.2
  refine ⟨hpar.trans hpar', y * x, ⟨C.mul_mem hpar hy.1 hx.1, ?_⟩, fun h0 => hy0 ?_⟩
  · rw [← Matrix.mul_assoc, corner_left c.idem hy.2, Matrix.mul_assoc, corner_right a.idem hx.2]
  · have : γ • y = 0 := by
      rw [← hyb, ← Matrix.mul_smul, ← hγx, ← Matrix.mul_assoc, h0, Matrix.zero_mul]
    exact (smul_eq_zero.1 this).resolve_left hγ

theorem Linked.refl (a : C.Node) : C.Linked a a :=
  ⟨rfl, a.p, ⟨a.mem, by rw [a.idem, a.idem]⟩, a.ne_zero⟩

variable (C)

instance nodeSetoid : Setoid C.Node where
  r := C.Linked
  iseqv := ⟨Linked.refl, Linked.symm, Linked.trans⟩

def V := Quotient C.nodeSetoid

def cls (a : C.Node) : C.V := Quotient.mk _ a

variable {C}

theorem cls_eq_iff {a b : C.Node} : C.cls a = C.cls b ↔ C.Linked a b := Quotient.eq

theorem exists_node (v : C.V) : ∃ r, ∃ a : C.Node, a.1 = r ∧ C.cls a = v := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep v
  exact ⟨a.1, a, rfl, rfl⟩

variable (C)

noncomputable def depth (v : C.V) : ℕ := sInf {r | ∃ a : C.Node, a.1 = r ∧ C.cls a = v}

theorem exists_rep (v : C.V) : ∃ a : C.Node, a.1 = C.depth v ∧ C.cls a = v :=
  Nat.sInf_mem (s := {r | ∃ a : C.Node, a.1 = r ∧ C.cls a = v}) (exists_node v)

noncomputable def rep (v : C.V) : C.Node := Classical.choose (C.exists_rep v)

variable {C}

theorem rep_fst (v : C.V) : (C.rep v).1 = C.depth v := (Classical.choose_spec (C.exists_rep v)).1

theorem cls_rep (v : C.V) : C.cls (C.rep v) = v := (Classical.choose_spec (C.exists_rep v)).2

theorem depth_le {a : C.Node} {v : C.V} (h : C.cls a = v) : C.depth v ≤ a.1 :=
  Nat.sInf_le ⟨a, rfl, h⟩

theorem linked_rep_iff {a : C.Node} {w : C.V} : C.Linked (C.rep w) a ↔ C.cls a = w := by
  rw [← cls_eq_iff, cls_rep, eq_comm]

variable (C)

noncomputable def homDim (a : C.Node) (s : ℕ) (e : HomMat N (level s) (level s)) : ℕ :=
  if (level a.1).1 = (level s).1 then Module.finrank ℂ (C.corner a.1 s e a.p)
  else 0

variable {C}

theorem homDim_zero (a : C.Node) (s : ℕ) : C.homDim a s 0 = 0 := by
  unfold homDim
  split_ifs
  · rw [(Submodule.eq_bot_iff (C.corner a.1 s 0 a.p)).2 fun z hz => by
      rw [← hz.2, Matrix.zero_mul, Matrix.zero_mul], finrank_bot]
  · rfl

theorem homDim_add {a : C.Node} {s : ℕ} {e f : HomMat N (level s) (level s)}
    (he : e ∈ C.hom s s) (hf : f ∈ C.hom s s)
    (hee : e * e = e) (hff : f * f = f) (hef : e * f = 0) (hfe : f * e = 0) :
    C.homDim a s (e + f) = C.homDim a s e + C.homDim a s f := by
  unfold homDim
  split_ifs with hpar
  swap
  · rfl
  have hidem : (e + f) * (e + f) = e + f := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hee, hff, hef, hfe, add_zero, zero_add]
  have piece : ∀ {g : HomMat N (level s) (level s)}, g ∈ C.hom s s →
      g * g = g → ∀ z ∈ C.corner a.1 s (e + f) a.p,
      g * z ∈ C.corner a.1 s g a.p := fun hg hgg z hz =>
    ⟨C.mul_mem hpar hg hz.1, by
      rw [← Matrix.mul_assoc, hgg, Matrix.mul_assoc, corner_right a.idem hz.2]⟩
  have glue : ∀ w : C.corner a.1 s e a.p × C.corner a.1 s f a.p,
      e * w.1.1 = w.1.1 ∧ f * w.2.1 = w.2.1 ∧ e * w.2.1 = 0 ∧ f * w.1.1 = 0 := fun w => by
    have h1 := corner_left hee w.1.2.2
    have h2 := corner_left hff w.2.2.2
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [← h2, ← Matrix.mul_assoc, hef, Matrix.zero_mul]
    · rw [← h1, ← Matrix.mul_assoc, hfe, Matrix.zero_mul]
  let φ : C.corner a.1 s (e + f) a.p ≃ₗ[ℂ]
      C.corner a.1 s e a.p × C.corner a.1 s f a.p :=
    { toFun z := (⟨e * z.1, piece he hee z.1 z.2⟩, ⟨f * z.1, piece hf hff z.1 z.2⟩)
      invFun w := ⟨w.1.1 + w.2.1, add_mem w.1.2.1 w.2.2.1, by
        obtain ⟨h1, h2, h3, h4⟩ := glue w
        simp only [Matrix.add_mul, Matrix.mul_add, h1, h2, h3, h4, add_zero, zero_add,
          corner_right a.idem w.1.2.2, corner_right a.idem w.2.2.2]⟩
      map_add' z z' := Prod.ext (Subtype.ext (Matrix.mul_add _ _ _))
        (Subtype.ext (Matrix.mul_add _ _ _))
      map_smul' c z := Prod.ext (Subtype.ext (Matrix.mul_smul _ c _))
        (Subtype.ext (Matrix.mul_smul _ c _))
      left_inv z := Subtype.ext (by
        show e * z.1 + f * z.1 = z.1
        rw [← Matrix.add_mul, corner_left hidem z.2.2])
      right_inv w := by
        obtain ⟨h1, h2, h3, h4⟩ := glue w
        exact Prod.ext (Subtype.ext (by
          show e * (w.1.1 + w.2.1) = w.1.1
          rw [Matrix.mul_add, h1, h3, add_zero])) (Subtype.ext (by
          show f * (w.1.1 + w.2.1) = w.2.1
          rw [Matrix.mul_add, h2, h4, zero_add])) }
  rw [φ.finrank_eq, Module.finrank_prod]

theorem homDim_sum {a : C.Node} {s : ℕ} {ι : Type*} (P : Finset ι)
    (f : ι → HomMat N (level s) (level s))
    (hmem : ∀ i ∈ P, f i ∈ C.hom s s) (hidem : ∀ i ∈ P, f i * f i = f i)
    (horth : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → f i * f j = 0) :
    C.homDim a s (∑ i ∈ P, f i) = ∑ i ∈ P, C.homDim a s (f i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [homDim_zero]
  | insert b P hb ih =>
    have hmem' : ∀ c ∈ P, f c ∈ C.hom s s :=
      fun c hc => hmem c (Finset.mem_insert_of_mem hc)
    have hidem' : ∀ c ∈ P, f c * f c = f c := fun c hc => hidem c (Finset.mem_insert_of_mem hc)
    have horth' : ∀ c ∈ P, ∀ d ∈ P, c ≠ d → f c * f d = 0 := fun c hc d hd =>
      horth c (Finset.mem_insert_of_mem hc) d (Finset.mem_insert_of_mem hd)
    have hbP : ∀ c ∈ P, b ≠ c := fun c hc hbc => hb (hbc ▸ hc)
    have hsum : (∑ c ∈ P, f c) * (∑ c ∈ P, f c) = ∑ c ∈ P, f c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single c (fun d hd hdc => horth' c hc d hd (Ne.symm hdc))
        (fun h => absurd hc h), hidem' c hc]
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      homDim_add (hmem b (Finset.mem_insert_self b P)) (Submodule.sum_mem _ hmem')
        (hidem b (Finset.mem_insert_self b P)) hsum
        (by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun c hc =>
          horth b (Finset.mem_insert_self b P) c (Finset.mem_insert_of_mem hc) (hbP c hc))
        (by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun c hc =>
          horth c (Finset.mem_insert_of_mem hc) b (Finset.mem_insert_self b P) (Ne.symm (hbP c hc))),
      ih hmem' hidem' horth']

theorem smul_eq_smul_of_linked {a b : C.Node} (hpar : (level a.1).1 = (level b.1).1)
    {x : HomMat N (level a.1) (level b.1)} (hx : x ∈ C.corner a.1 b.1 b.p a.p)
    (hx0 : x ≠ 0) : ∃ γ : ℂ, γ ≠ 0 ∧ xᴴ * x = γ • a.p ∧ x * xᴴ = γ • b.p := by
  obtain ⟨γ, hγ, hγx⟩ := exists_smul_of_corner hpar hx hx0
  have hxt := conjTranspose_mem_corner hpar b.star a.star hx
  obtain ⟨γ', -, hγ'x⟩ := exists_smul_of_corner hpar.symm hxt
    (fun h0 => hx0 (by rw [← conjTranspose_conjTranspose x, h0, conjTranspose_zero]))
  rw [conjTranspose_conjTranspose] at hγ'x
  have hsame : γ • x = γ' • x := by
    calc γ • x = x * (γ • a.p) := by rw [Matrix.mul_smul, corner_right a.idem hx.2]
      _ = x * xᴴ * x := by rw [← hγx, Matrix.mul_assoc]
      _ = γ' • x := by rw [hγ'x, Matrix.smul_mul, corner_left b.idem hx.2]
  have : γ = γ' := by
    by_contra hne
    apply hx0
    have := sub_eq_zero.2 hsame
    rw [← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  exact ⟨γ, hγ, hγx, this ▸ hγ'x⟩

open scoped Classical in
theorem homDim_node (a b : C.Node) : C.homDim a b.1 b.p = if C.Linked a b then 1 else 0 := by
  unfold homDim
  by_cases hpar : (level a.1).1 = (level b.1).1
  · rw [ite_eq_left hpar]
    by_cases hl : C.Linked a b
    · rw [ite_eq_left hl]
      obtain ⟨-, x, hx, hx0⟩ := hl
      obtain ⟨γ, hγ, -, hγx⟩ := smul_eq_smul_of_linked hpar hx hx0
      refine (finrank_eq_one_iff_of_ne_zero' (⟨x, hx⟩ : C.corner _ _ b.p a.p)
        (fun h => hx0 (congrArg Subtype.val h))).2 fun z => ?_
      have hzp : z.1 * a.p = z.1 := corner_right a.idem z.2.2
      have hpx : a.p * xᴴ = xᴴ := by
        have := congrArg conjTranspose (corner_right a.idem hx.2)
        rwa [conjTranspose_mul, a.star] at this
      have hcorner : a.p * (xᴴ * z.1) * a.p = xᴴ * z.1 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hzp, ← Matrix.mul_assoc, hpx]
      obtain ⟨c, hc⟩ := eq_smul_of_corner (fun _ h => C.conjTranspose_mem_homAlg h) a.mem
        a.2.2.2.1 a.2.2.2.2
        (C.mul_mem hpar (C.conjTranspose_mem hpar hx.1) z.2.1) hcorner
      refine ⟨γ⁻¹ * c, Subtype.ext ?_⟩
      show (γ⁻¹ * c) • x = z.1
      calc (γ⁻¹ * c) • x = γ⁻¹ • (x * (c • a.p)) := by
            rw [Matrix.mul_smul, corner_right a.idem hx.2, smul_smul]
        _ = γ⁻¹ • ((γ • b.p) * z.1) := by rw [← hc, ← hγx, Matrix.mul_assoc]
        _ = z.1 := by rw [Matrix.smul_mul, corner_left b.idem z.2.2, smul_smul,
            inv_mul_cancel₀ hγ, one_smul]
    · rw [ite_eq_right hl, (Submodule.eq_bot_iff _).2 fun z hz =>
        by_contra fun h => hl ⟨hpar, z, hz, h⟩, finrank_bot]
  · rw [ite_eq_right hpar, ite_eq_right fun h => hpar h.1]

theorem homDim_eq_of_iso {a : C.Node} {s s' : ℕ} (hss : (level s).1 = (level s').1)
    {e : HomMat N (level s) (level s)} {e' : HomMat N (level s') (level s')}
    (he : e * e = e) (he' : e' * e' = e')
    {u : HomMat N (level s) (level s')} {u' : HomMat N (level s') (level s)}
    (hu : u ∈ C.hom s s') (hu' : u' ∈ C.hom s' s)
    (h1 : e' * u = u) (h2 : e * u' = u') (h3 : u' * u = e) (h4 : u * u' = e') :
    C.homDim a s e = C.homDim a s' e' := by
  unfold homDim
  rw [← hss]
  split_ifs with hpar
  swap
  · rfl
  let φ : C.corner a.1 s e a.p ≃ₗ[ℂ] C.corner a.1 s' e' a.p :=
    { toFun z := ⟨u * z.1, C.mul_mem hpar hu z.2.1, by
        rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, corner_right a.idem z.2.2]⟩
      invFun w := ⟨u' * w.1, C.mul_mem (hpar.trans hss) hu' w.2.1, by
        rw [← Matrix.mul_assoc, h2, Matrix.mul_assoc, corner_right a.idem w.2.2]⟩
      map_add' z z' := Subtype.ext (Matrix.mul_add _ _ _)
      map_smul' c z := Subtype.ext (Matrix.mul_smul _ c _)
      left_inv z := Subtype.ext (by
        show u' * (u * z.1) = z.1
        rw [← Matrix.mul_assoc, h3, corner_left he z.2.2])
      right_inv w := Subtype.ext (by
        show u * (u' * w.1) = w.1
        rw [← Matrix.mul_assoc, h4, corner_left he' w.2.2]) }
  exact φ.finrank_eq

theorem homDim_addStrand_of_linked {a b c : C.Node} (h : C.Linked b c) :
    C.homDim a (b.1 + 1) (addStrand b.1 b.1 b.p) =
      C.homDim a (c.1 + 1) (addStrand c.1 c.1 c.p) := by
  obtain ⟨hpar, x, hx, hx0⟩ := h
  obtain ⟨γ, hγ, hγx, hγx'⟩ := smul_eq_smul_of_linked hpar hx hx0
  have hpar' : (level (b.1 + 1)).1 = (level (c.1 + 1)).1 := by
    have := level_fst_eq_iff.1 hpar
    rw [level_fst_eq_iff]
    omega
  have hbx : b.p * xᴴ = xᴴ := by
    rw [← b.star, ← conjTranspose_mul, corner_right b.idem hx.2]
  let F := fun {s t : ℕ} (T : HomMat N (level s) (level t)) => addStrand s t T
  have e1 : F b.p * F b.p = F b.p := by simp only [F]; rw [← addStrand_mul rfl rfl, b.idem]
  have e2 : F c.p * F c.p = F c.p := by simp only [F]; rw [← addStrand_mul rfl rfl, c.idem]
  have e3 : F c.p * F x = F x := by
    simp only [F]; rw [← addStrand_mul hpar rfl, corner_left c.idem hx.2]
  have e4 : F b.p * F (γ⁻¹ • xᴴ) = F (γ⁻¹ • xᴴ) := by
    simp only [F]; rw [← addStrand_mul hpar.symm rfl, Matrix.mul_smul, hbx]
  have e5 : F (γ⁻¹ • xᴴ) * F x = F b.p := by
    simp only [F]
    rw [← addStrand_mul hpar hpar.symm, Matrix.smul_mul, hγx, smul_smul, inv_mul_cancel₀ hγ,
      one_smul]
  have e6 : F x * F (γ⁻¹ • xᴴ) = F c.p := by
    simp only [F]
    rw [← addStrand_mul hpar.symm hpar, Matrix.mul_smul, hγx', smul_smul, inv_mul_cancel₀ hγ,
      one_smul]
  exact homDim_eq_of_iso hpar' e1 e2 (C.addStrand_mem hpar hx.1)
    (C.addStrand_mem hpar.symm (Submodule.smul_mem _ _ (C.conjTranspose_mem hpar hx.1)))
    e3 e4 e5 e6

variable (C)

noncomputable def edgeNum (v w : C.V) : ℕ :=
  C.homDim (C.rep w) ((C.rep v).1 + 1) (addStrand (C.rep v).1 (C.rep v).1 (C.rep v).p)

variable {C}

theorem edgeNum_eq {a : C.Node} {v : C.V} (ha : C.cls a = v) (w : C.V) :
    C.edgeNum v w = C.homDim (C.rep w) (a.1 + 1) (addStrand a.1 a.1 a.p) :=
  homDim_addStrand_of_linked (linked_rep_iff.2 ha)

theorem edgeNum_symm (v w : C.V) : C.edgeNum v w = C.edgeNum w v := by
  unfold edgeNum homDim
  have hiff : (level (C.rep w).1).1 = (level ((C.rep v).1 + 1)).1 ↔
      (level (C.rep v).1).1 = (level ((C.rep w).1 + 1)).1 := by
    rw [level_fst_eq_iff, level_fst_eq_iff]
    omega
  by_cases hp : (level (C.rep w).1).1 = (level ((C.rep v).1 + 1)).1
  · have hp' := hiff.1 hp
    rw [ite_eq_left hp, ite_eq_left hp']
    have hrec := C.finrank_corner_reciprocity hp'.symm (C.rep w).mem (C.rep v).mem
    refine hrec.symm.trans ?_
    have hF : (addStrand (C.rep w).1 (C.rep w).1 (C.rep w).p)ᴴ =
        addStrand (C.rep w).1 (C.rep w).1 (C.rep w).p := by
      rw [← addStrand_conjTranspose rfl, (C.rep w).star]
    exact finrank_eq_of_conjTranspose _ _
      (fun x hx => conjTranspose_mem_corner hp'.symm (C.rep v).star hF hx)
      (fun y hy => conjTranspose_mem_corner hp' hF (C.rep v).star hy)
  · rw [ite_eq_right hp, ite_eq_right (mt hiff.2 hp)]

theorem isStarProjection_addStrand {r : ℕ} {p : HomMat N (level r) (level r)}
    (hp : IsStarProjection p) : IsStarProjection (addStrand r r p) := by
  refine ⟨?_, ?_⟩
  · show addStrand r r p * addStrand r r p = addStrand r r p
    rw [← addStrand_mul rfl rfl, hp.isIdempotentElem.eq]
  · show (addStrand r r p)ᴴ = addStrand r r p
    rw [← addStrand_conjTranspose rfl, show pᴴ = p from hp.isSelfAdjoint.star_eq]

instance uniqueLevelZero : Unique (Fin (level 0).2 → Fin N) :=
  show Unique (Fin 0 → Fin N) from inferInstance

variable (C)

def rootNode : C.Node :=
  ⟨0, 1, C.one_mem _, ⟨.one, .one _⟩, isMinimalIn_one _⟩

noncomputable def root : C.V := C.cls C.rootNode

def nodeOf {s : ℕ} {e : HomMat N (level s) (level s)} {P : Finset (HomMat N (level s) (level s))}
    (hP : IsDecomposition (C.homAlg s) P e) (b : P) : C.Node :=
  ⟨s, b.1, hP.1 b.1 b.2⟩

variable {C}

theorem eq_rootNode {a : C.Node} (h : a.1 = 0) : a = C.rootNode := by
  obtain ⟨r, p, hp⟩ := a
  simp only at h
  subst h
  obtain hp0 | hp1 := (isMinimalIn_one (C.homAlg 0)).2 p hp.1 hp.2.1 (Matrix.one_mul p)
  · exact absurd hp0 hp.2.2.1
  · subst hp1
    rfl

theorem cls_eq_root {a : C.Node} (h : a.1 = 0) : C.cls a = C.root := by
  rw [eq_rootNode h]
  rfl

theorem depth_eq_zero_iff (v : C.V) : C.depth v = 0 ↔ v = C.root := by
  refine ⟨fun h => ?_, fun h => Nat.le_zero.1 (h ▸ depth_le (rfl : C.cls C.rootNode = C.root))⟩
  rw [← cls_rep v]
  exact cls_eq_root ((rep_fst v).trans h)

theorem exists_decomposition_one (s : ℕ) :
    ∃ P, IsDecomposition (C.homAlg s) P (1 : HomMat N (level s) (level s)) :=
  exists_decomposition (Subalgebra.one_mem _) ⟨.one, .one _⟩

theorem exists_decomposition_addStrand (a : C.Node) :
    ∃ P, IsDecomposition (C.homAlg (a.1 + 1)) P (addStrand a.1 a.1 a.p) :=
  exists_decomposition (C.addStrand_mem rfl a.mem) (isStarProjection_addStrand a.2.2.2.1)

open scoped Classical in
theorem homDim_eq_card {s : ℕ} {e : HomMat N (level s) (level s)}
    {P : Finset (HomMat N (level s) (level s))} (hP : IsDecomposition (C.homAlg s) P e)
    (a : C.Node) :
    C.homDim a s e = ∑ b ∈ P.attach, if C.Linked a (C.nodeOf hP b) then 1 else 0 := by
  have h := homDim_sum (a := a) P (fun b => b) (fun b hb => (hP.1 b hb).1)
    (fun b hb => (hP.1 b hb).2.1.isIdempotentElem.eq) hP.2.1
  have h' : C.homDim a s e = C.homDim a s (∑ b ∈ P, b) := by rw [hP.2.2]
  rw [h', h, ← Finset.sum_attach]
  exact Finset.sum_congr rfl fun b _ => homDim_node a (C.nodeOf hP b)

theorem exists_linked_of_homDim_ne_zero {s : ℕ} {e : HomMat N (level s) (level s)}
    {P : Finset (HomMat N (level s) (level s))} (hP : IsDecomposition (C.homAlg s) P e)
    {w : C.V} (h : C.homDim (C.rep w) s e ≠ 0) : ∃ b, C.cls (C.nodeOf hP b) = w := by
  classical
  rw [homDim_eq_card hP] at h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hl : C.Linked (C.rep w) (C.nodeOf hP b)
  · exact ⟨b, linked_rep_iff.1 hl⟩
  · exact absurd (by simp [hl]) hb

theorem finsum_homDim_mul {s : ℕ} {e : HomMat N (level s) (level s)}
    {P : Finset (HomMat N (level s) (level s))} (hP : IsDecomposition (C.homAlg s) P e)
    {R : Type*} [CommSemiring R] (f : C.V → R) :
    ∑ᶠ w, (C.homDim (C.rep w) s e : R) * f w = ∑ b ∈ P.attach, f (C.cls (C.nodeOf hP b)) := by
  classical
  let T := P.attach.image fun b => C.cls (C.nodeOf hP b)
  have hsub : Function.support (fun w => (C.homDim (C.rep w) s e : R) * f w) ⊆ T := by
    intro w hw
    have h0 : C.homDim (C.rep w) s e ≠ 0 := fun h0 => hw (by simp [h0])
    obtain ⟨b, hb⟩ := exists_linked_of_homDim_ne_zero hP h0
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, Finset.mem_attach _ _, hb⟩)
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simp_rw [homDim_eq_card hP, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (C.cls (C.nodeOf hP b))]
  · rw [ite_eq_left (linked_rep_iff.2 rfl), Nat.cast_one, one_mul]
  · intro w _ hw
    rw [ite_eq_right fun h => hw (linked_rep_iff.1 h).symm, Nat.cast_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_image.2 ⟨b, Finset.mem_attach _ _, rfl⟩) h

theorem depth_step_of_edgeNum {v w : C.V} (h : C.edgeNum v w ≠ 0) :
    C.depth w ≤ C.depth v + 1 ∧ C.depth w % 2 = (C.depth v + 1) % 2 := by
  obtain ⟨P, hP⟩ := exists_decomposition_addStrand (C.rep v)
  have h' : C.homDim (C.rep w) ((C.rep v).1 + 1)
      (addStrand (C.rep v).1 (C.rep v).1 (C.rep v).p) ≠ 0 := h
  obtain ⟨b, hb⟩ := exists_linked_of_homDim_ne_zero hP h'
  refine ⟨(depth_le hb).trans (by simp [nodeOf, rep_fst]), ?_⟩
  unfold homDim at h'
  split_ifs at h' with hpar
  · rw [level_fst_eq_iff, rep_fst, rep_fst] at hpar
    exact hpar
  · exact absurd rfl h'

theorem depth_step (v w : C.V) (h : C.edgeNum v w ≠ 0) :
    C.depth w = C.depth v + 1 ∨ C.depth v = C.depth w + 1 := by
  have h1 := depth_step_of_edgeNum h
  have h2 := depth_step_of_edgeNum (edgeNum_symm v w ▸ h)
  omega

theorem homDim_self_one (a : C.Node) : 1 ≤ C.homDim a a.1 1 := by
  have hq : (1 - a.p) * (1 - a.p) = 1 - a.p := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, a.idem, sub_self, sub_zero]
  have h := homDim_add (a := a) a.mem (sub_mem (C.one_mem _) a.mem) a.idem hq
    (by rw [Matrix.mul_sub, Matrix.mul_one, a.idem, sub_self])
    (by rw [Matrix.sub_mul, Matrix.one_mul, a.idem, sub_self])
  rw [add_sub_cancel] at h
  rw [h, homDim_node a a, ite_eq_left (Linked.refl a)]
  exact Nat.le_add_right 1 _

theorem homDim_addStrand_sum (a : C.Node) {r : ℕ} {e : HomMat N (level r) (level r)}
    {P : Finset (HomMat N (level r) (level r))} (hP : IsDecomposition (C.homAlg r) P e) :
    C.homDim a (r + 1) (addStrand r r e) =
      ∑ b ∈ P.attach, C.homDim a (r + 1) (addStrand r r b.1) := by
  rw [← hP.2.2, ← Finset.sum_attach P (fun b => b), addStrand_sum]
  refine homDim_sum _ _ (fun b _ => C.addStrand_mem rfl (hP.1 b.1 b.2).1)
    (fun b _ => (isStarProjection_addStrand (hP.1 b.1 b.2).2.1).isIdempotentElem.eq)
    fun b _ c _ hbc => ?_
  have h0 : addStrand r r b.1 * addStrand r r c.1 = 0 := by
    rw [← addStrand_mul rfl rfl, hP.2.1 b.1 b.2 c.1 c.2 (fun h => hbc (Subtype.ext h)), addStrand_zero]
  exact h0

theorem homDim_one_succ (a : C.Node) {r : ℕ} {P : Finset (HomMat N (level r) (level r))}
    (hP : IsDecomposition (C.homAlg r) P 1) :
    C.homDim a (r + 1) 1 = ∑ b ∈ P.attach, C.homDim a (r + 1) (addStrand r r b.1) := by
  rw [← homDim_addStrand_sum a hP, addStrand_one]

theorem exists_parent (v : C.V) (hv : v ≠ C.root) :
    ∃ u, C.edgeNum u v ≠ 0 ∧ C.depth v = C.depth u + 1 := by
  obtain ⟨s, hs⟩ : ∃ s, C.depth v = s + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hv ((depth_eq_zero_iff v).1 h)
  obtain ⟨P, hP⟩ := exists_decomposition_one (C := C) s
  have hpos : 1 ≤ C.homDim (C.rep v) (s + 1) 1 := by
    have key : ∀ t, (C.rep v).1 = t → 1 ≤ C.homDim (C.rep v) t 1 := by
      rintro t rfl
      exact homDim_self_one _
    exact key _ ((rep_fst v).trans hs)
  rw [homDim_one_succ _ hP] at hpos
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hpos)
  have hedge : C.edgeNum (C.cls (C.nodeOf hP b)) v ≠ 0 := by
    rw [edgeNum_eq rfl]
    exact hb
  refine ⟨_, hedge, ?_⟩
  have hu : C.depth (C.cls (C.nodeOf hP b)) ≤ s := depth_le rfl
  rcases depth_step _ _ hedge with h | h <;> omega

theorem locallyFinite (v : C.V) : {w | C.edgeNum v w ≠ 0}.Finite := by
  classical
  obtain ⟨P, hP⟩ := exists_decomposition_addStrand (C.rep v)
  refine (P.attach.image fun b => C.cls (C.nodeOf hP b)).finite_toSet.subset fun w hw => ?_
  obtain ⟨b, hb⟩ := exists_linked_of_homDim_ne_zero hP (show C.homDim (C.rep w) ((C.rep v).1 + 1)
    (addStrand (C.rep v).1 (C.rep v).1 (C.rep v).p) ≠ 0 from hw)
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b, Finset.mem_attach _ _, hb⟩)

variable (C)

noncomputable abbrev principalGraph : RootedGraph where
  V := C.V
  root := C.root
  edges := C.edgeNum
  depth := C.depth
  edges_symm := edgeNum_symm
  locallyFinite := locallyFinite
  depth_eq_zero := depth_eq_zero_iff
  depth_step := depth_step
  exists_parent := exists_parent

variable {C}

theorem walks_root (r : ℕ) (v : C.V) :
    C.principalGraph.walks r C.principalGraph.root v = C.homDim (C.rep v) r 1 := by
  classical
  induction r generalizing v with
  | zero =>
    rw [RootedGraph.walks_zero]
    change _ = C.homDim (C.rep v) C.rootNode.1 C.rootNode.p
    rw [homDim_node]
    by_cases h : C.Linked (C.rep v) C.rootNode
    · rw [ite_eq_left h]
      exact ite_eq_left (linked_rep_iff.1 h : C.cls C.rootNode = v)
    · rw [ite_eq_right h]
      exact ite_eq_right fun h' : C.cls C.rootNode = v => h (linked_rep_iff.2 h')
  | succ r ih =>
    obtain ⟨P, hP⟩ := exists_decomposition_one (C := C) r
    rw [RootedGraph.walks_succ_last]
    simp_rw [ih]
    have hsub : Function.support (fun t => (C.homDim (C.rep t) r 1 : ℕ) * C.edgeNum t v) ⊆
        C.principalGraph.nbr v := fun t ht => by
      refine Finset.mem_coe.2 (RootedGraph.mem_nbr.2 ?_)
      change C.edgeNum v t ≠ 0
      rw [edgeNum_symm]
      exact right_ne_zero_of_mul ht
    rw [← finsum_eq_sum_of_support_subset _ hsub]
    have h := finsum_homDim_mul hP (R := ℕ) fun t => C.edgeNum t v
    simp only [Nat.cast_id] at h
    change ∑ᶠ t, C.homDim (C.rep t) r 1 * C.edgeNum t v = _
    rw [h, homDim_one_succ _ hP]
    exact Finset.sum_congr rfl fun b _ => edgeNum_eq rfl v

theorem strands_mem {s : ℕ} {x : HomMat N (level s) (level s)} (hx : x ∈ C.hom s s) :
    ∀ r, strands s r x ∈ C.hom (s + r) (s + r)
  | 0 => hx
  | r + 1 => C.addStrand_mem rfl (strands_mem hx r)

theorem isStarProjection_strands {s : ℕ} {x : HomMat N (level s) (level s)}
    (hx : IsStarProjection x) : ∀ r, IsStarProjection (strands s r x)
  | 0 => hx
  | r + 1 => isStarProjection_addStrand (isStarProjection_strands hx r)

theorem walks_cls (a : C.Node) (r : ℕ) (w : C.V) :
    C.principalGraph.walks r (C.cls a) w = C.homDim (C.rep w) (a.1 + r) (strands a.1 r a.p) := by
  classical
  induction r generalizing w with
  | zero =>
    rw [RootedGraph.walks_zero]
    change _ = C.homDim (C.rep w) a.1 a.p
    rw [homDim_node]
    by_cases h : C.Linked (C.rep w) a
    · rw [ite_eq_left h]
      exact ite_eq_left (linked_rep_iff.1 h)
    · rw [ite_eq_right h]
      exact ite_eq_right fun h' => h (linked_rep_iff.2 h')
  | succ r ih =>
    obtain ⟨P, hP⟩ := exists_decomposition (S := C.homAlg (a.1 + r)) (strands_mem a.mem r)
      (isStarProjection_strands a.2.2.2.1 r)
    rw [RootedGraph.walks_succ_last]
    simp_rw [ih]
    have hsub : Function.support
        (fun t => (C.homDim (C.rep t) (a.1 + r) (strands a.1 r a.p) : ℕ) * C.edgeNum t w) ⊆
        C.principalGraph.nbr w := fun t ht => by
      refine Finset.mem_coe.2 (RootedGraph.mem_nbr.2 ?_)
      change C.edgeNum w t ≠ 0
      rw [edgeNum_symm]
      exact right_ne_zero_of_mul ht
    rw [← finsum_eq_sum_of_support_subset _ hsub]
    have h := finsum_homDim_mul hP (R := ℕ) fun t => C.edgeNum t w
    simp only [Nat.cast_id] at h
    change ∑ᶠ t, C.homDim (C.rep t) (a.1 + r) (strands a.1 r a.p) * C.edgeNum t w = _
    rw [h]
    change _ = C.homDim (C.rep w) (a.1 + r + 1) (addStrand (a.1 + r) (a.1 + r) (strands a.1 r a.p))
    rw [homDim_addStrand_sum _ hP]
    exact Finset.sum_congr rfl fun b _ => edgeNum_eq rfl w

theorem corner_one_one (a b : ℕ) : C.corner a b 1 1 = C.hom a b :=
  Submodule.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, by rw [Matrix.one_mul, Matrix.mul_one]⟩⟩

theorem walks_root_root (r : ℕ) :
    C.principalGraph.walks (2 * r) C.principalGraph.root C.principalGraph.root =
      Module.finrank ℂ (C.hom 0 (2 * r)) := by
  rw [walks_root]
  change C.homDim (C.rep C.root) _ 1 = _
  rw [eq_rootNode ((rep_fst C.root).trans ((depth_eq_zero_iff _).2 rfl))]
  unfold homDim
  rw [ite_eq_left (level_fst_eq_iff.2 (by simp [rootNode]))]
  change Module.finrank ℂ (C.corner 0 (2 * r) 1 1) = _
  rw [corner_one_one]

variable (N) in
noncomputable def weight (r : ℕ) : ℝ := if (level r).1 then (√N)⁻¹ else 1

noncomputable def tau (r : ℕ) (e : HomMat N (level r) (level r)) : ℝ :=
  (trace e).re * weight N r

variable (C) in
noncomputable def mu (v : C.V) : ℝ := tau (C.rep v).1 (C.rep v).p

theorem tau_pos (hN : 0 < N) (a : C.Node) : 0 < tau a.1 a.p := by
  refine mul_pos (trace_re_pos a.2.2.2.1 a.ne_zero) ?_
  unfold weight
  split_ifs
  · exact inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hN))
  · exact one_pos

theorem tau_linked {a b : C.Node} (h : C.Linked a b) : tau a.1 a.p = tau b.1 b.p := by
  obtain ⟨hpar, x, hx, hx0⟩ := h
  obtain ⟨γ, hγ, hγx, hγx'⟩ := smul_eq_smul_of_linked hpar hx hx0
  have htr : γ * trace a.p = γ * trace b.p := by
    rw [← smul_eq_mul, ← trace_smul, ← smul_eq_mul, ← trace_smul, ← hγx, ← hγx',
      Matrix.trace_mul_comm]
  unfold tau weight
  rw [mul_left_cancel₀ hγ htr, hpar]

theorem mu_cls (a : C.Node) : C.mu (C.cls a) = tau a.1 a.p :=
  tau_linked (linked_rep_iff.2 rfl)

theorem trace_tensorX : ∀ (ℓ : Level) (e : HomMat N ℓ ℓ),
    trace (tensorX ℓ ℓ e) = (if ℓ.1 then 1 else (N : ℂ)) * trace e
  | (false, k), e => by
    change trace (extendRect e) = (N : ℂ) * trace e
    simp only [trace, diag, extendRect, of_apply, ite_true]
    rw [sum_snoc]
    simp only [Fin.init_snoc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  | (true, k), e => by
    change trace e = 1 * trace e
    rw [one_mul]

theorem tau_addStrand (hN : 0 < N) (r : ℕ) (e : HomMat N (level r) (level r)) :
    tau (r + 1) (addStrand r r e) = √N * tau r e := by
  have hs0 : (√N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)).ne'
  have key : (N : ℝ) * (√N)⁻¹ = √N := by rw [← div_eq_mul_inv, Real.div_sqrt]
  calc tau (r + 1) (addStrand r r e)
      = (trace (tensorX (level r) (level r) e)).re * weight N (r + 1) := rfl
    _ = ((if (level r).1 then 1 else (N : ℂ)) * trace e).re *
        (if !(level r).1 then (√N)⁻¹ else 1) := by
      rw [trace_tensorX, weight, show (level (r + 1)).1 = !(level r).1 from next_fst_ne _]
    _ = √N * tau r e := ?_
  unfold tau weight
  cases (level r).1
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, mul_one]
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    linear_combination (trace e).re * key
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one]
    field_simp

theorem mu_eigen (hN : 0 < N) (v : C.V) :
    ∑ᶠ w, (C.edgeNum v w : ℝ) * C.mu w = √N * C.mu v := by
  obtain ⟨P, hP⟩ := exists_decomposition_addStrand (C.rep v)
  have h := finsum_homDim_mul hP (R := ℝ) C.mu
  change ∑ᶠ w, (C.homDim (C.rep w) ((C.rep v).1 + 1)
    (addStrand (C.rep v).1 (C.rep v).1 (C.rep v).p) : ℝ) * C.mu w = _
  rw [h]
  simp_rw [mu_cls]
  have hsum : ∑ b ∈ P.attach, tau (C.nodeOf hP b).1 (C.nodeOf hP b).p =
      tau ((C.rep v).1 + 1) (∑ b ∈ P.attach, b.1) := by
    simp only [tau, trace_sum, Complex.re_sum, Finset.sum_mul]
    rfl
  rw [hsum, Finset.sum_attach P (fun b => b), hP.2.2, tau_addStrand hN]
  rfl

end Category

namespace MagicUnitary

variable (M : MagicUnitary N A)

noncomputable abbrev principalGraph : RootedGraph := M.category.principalGraph

variable {M}

noncomputable def colVec (r : ℕ) : HomMat N (level 0) (false, r) →ₗ[ℂ] Word N → ℂ where
  toFun T I := if h : I.length = r then T (fun i => I[i.1]'(h.symm ▸ i.2)) default else 0
  map_add' T S := funext fun I => by
    by_cases h : I.length = r <;> simp [h]
  map_smul' c T := funext fun I => by
    by_cases h : I.length = r <;> simp [h]

theorem colVec_ofFn {r : ℕ} (T : HomMat N (level 0) (false, r)) (g : Fin r → Fin N) :
    colVec r T (List.ofFn g) = T g default := by
  simp [colVec]

theorem exists_eq_ofFn {r : ℕ} {I : Word N} (hI : I.length = r) :
    ∃ g : Fin r → Fin N, I = List.ofFn g :=
  ⟨fun i => I[i.1]'(hI.symm ▸ i.2), List.ext_getElem (by simp [hI]) fun _ _ _ => by simp⟩

theorem colVec_injective (r : ℕ) : Function.Injective (colVec (N := N) r) := fun T S h =>
  Matrix.ext fun g d => by
    rw [Subsingleton.elim d default, ← colVec_ofFn T g, ← colVec_ofFn S g, h]

theorem isFixed_colVec_iff {r : ℕ} (T : HomMat N (level 0) (false, r)) :
    M.IsFixed r (colVec r T) ↔ M.unitaryMatrix r * T.map (algebraMap ℂ A) =
      T.map (algebraMap ℂ A) * M.unitaryMatrix (level 0).2 := by
  have key : ∀ g : Fin r → Fin N,
      ∑ J ∈ words N r, colVec r T J • M.coeff (List.ofFn g) J =
        (M.unitaryMatrix r * T.map (algebraMap ℂ A)) g default := fun g => by
    rw [sum_words_eq_sum_ofFn, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [colVec_ofFn, Algebra.smul_def, Algebra.commutes]
    rfl
  have hright : ∀ g : Fin r → Fin N,
      (T.map (algebraMap ℂ A) * M.unitaryMatrix (level 0).2) g default =
        colVec r T (List.ofFn g) • 1 := fun g => by
    rw [Matrix.mul_apply, Fintype.sum_unique, colVec_ofFn, Algebra.smul_def, mul_one]
    change _ * M.coeff [] [] = _
    rw [show M.coeff [] [] = 1 from rfl, mul_one]
    rfl
  constructor
  · intro hfix
    ext g d
    rw [Subsingleton.elim d default, ← key, hright, hfix _ (List.length_ofFn)]
  · intro h I hI
    obtain ⟨g, rfl⟩ := exists_eq_ofFn hI
    rw [key, h, hright]

theorem map_colVec (r : ℕ) :
    (M.homSpace (level 0) (false, r)).map (colVec r) = M.fixedSpace r := by
  ext z
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨(M.isFixed_colVec_iff T).2 hT.1, fun I hI => by simp [colVec, hI]⟩
  · rintro ⟨hfix, hzero⟩
    let T : HomMat N (level 0) (false, r) := Matrix.of fun g _ => z (List.ofFn g)
    have hTz : colVec r T = z := funext fun I => by
      by_cases hI : I.length = r
      · obtain ⟨g, rfl⟩ := exists_eq_ofFn hI
        rw [colVec_ofFn]
        rfl
      · rw [hzero I hI]
        simp [colVec, hI]
    exact ⟨T, ⟨(M.isFixed_colVec_iff T).1 (hTz ▸ hfix), fun h => absurd h Bool.false_ne_true⟩, hTz⟩

theorem finrank_homSpace_level_zero (r : ℕ) :
    Module.finrank ℂ (M.homSpace (level 0) (level (2 * r))) = Module.finrank ℂ (M.fixedSpace r) := by
  rw [level_two_mul, ← M.map_colVec r]
  exact (Submodule.equivMapOfInjective _ (colVec_injective r) _).finrank_eq

theorem walks_root_root (r : ℕ) :
    M.principalGraph.walks (2 * r) M.principalGraph.root M.principalGraph.root =
      Module.finrank ℂ (M.fixedSpace r) :=
  (Category.walks_root_root r).trans (M.finrank_homSpace_level_zero r)

theorem jones_2021_principalGraph (hN : 0 < N)
    (hBP : Infinite M.principalGraph.V → M.principalGraph.IsPath 6 → ∀ d,
      ¬ M.principalGraph.IsPath (d + 2) →
        ¬ (M.principalGraph.IsStable (d + 1) ∧ M.principalGraph.IsStable (d + 2))) :
    ∃ Γ : RootedGraph,
      (∀ r, Module.finrank ℂ (M.fixedSpace r) = Γ.walks (2 * r) Γ.root Γ.root) ∧
      (∃ μ : Γ.V → ℝ, (∀ v, 0 < μ v) ∧ ∀ v, ∑ᶠ w, (Γ.edges v w : ℝ) * μ w = √N * μ v) ∧
      (Infinite Γ.V → Γ.IsPath 6 → ∀ d, ¬ Γ.IsPath (d + 2) →
        ¬ (Γ.IsStable (d + 1) ∧ Γ.IsStable (d + 2))) :=
  ⟨M.principalGraph, fun r => (walks_root_root r).symm,
    ⟨M.category.mu, fun _ => Category.tau_pos hN _, Category.mu_eigen hN⟩, hBP⟩

end MagicUnitary

end MaxQSub.General
