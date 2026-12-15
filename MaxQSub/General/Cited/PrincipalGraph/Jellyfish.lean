import MaxQSub.General.Cited.PrincipalGraph.Basic
import MaxQSub.General.Cited.PrincipalGraph.Tail

namespace MaxQSub.General

open Matrix

variable {N : ℕ}

theorem mul_mem_span {p q r : Type*} [Fintype q] {S : Set (Matrix p q ℂ)} {T : Set (Matrix q r ℂ)}
    {U : Submodule ℂ (Matrix p r ℂ)} (h : ∀ x ∈ S, ∀ y ∈ T, x * y ∈ U) {x : Matrix p q ℂ}
    {y : Matrix q r ℂ} (hx : x ∈ Submodule.span ℂ S) (hy : y ∈ Submodule.span ℂ T) : x * y ∈ U := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => rw [Matrix.mul_zero]; exact U.zero_mem
    | add y z _ _ h1 h2 => rw [Matrix.mul_add]; exact U.add_mem h1 h2
    | smul c y _ h1 => rw [Matrix.mul_smul]; exact U.smul_mem c h1
  | zero => rw [Matrix.zero_mul]; exact U.zero_mem
  | add x z _ _ h1 h2 => rw [Matrix.add_mul]; exact U.add_mem h1 h2
  | smul c x _ h1 => rw [Matrix.smul_mul]; exact U.smul_mem c h1

theorem conjTranspose_mem_span {p q : Type*} {S : Set (Matrix p q ℂ)}
    {U : Submodule ℂ (Matrix q p ℂ)} (h : ∀ x ∈ S, xᴴ ∈ U) {x : Matrix p q ℂ}
    (hx : x ∈ Submodule.span ℂ S) : xᴴ ∈ U := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [conjTranspose_zero]; exact U.zero_mem
  | add x z _ _ h1 h2 => rw [conjTranspose_add]; exact U.add_mem h1 h2
  | smul c x _ h1 => rw [conjTranspose_smul]; exact U.smul_mem _ h1

theorem map_mem_span {E F : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid F] [Module ℂ F]
    (f : E →ₗ[ℂ] F) {S : Set E} {U : Submodule ℂ F} (h : ∀ x ∈ S, f x ∈ U) {x : E}
    (hx : x ∈ Submodule.span ℂ S) : f x ∈ U :=
  (Submodule.span_le (p := U.comap f)).2 h hx

theorem two_step_induction {a : ℕ} {P : ℕ → Prop} (h0 : P a)
    (hs : ∀ M, a ≤ M → M % 2 = a % 2 → P M → P (M + 2)) :
    ∀ M, a ≤ M → M % 2 = a % 2 → P M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM hpar
    rcases Nat.lt_or_ge M (a + 2) with h | h
    · obtain rfl : M = a := by omega
      exact h0
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
      exact hs M' (by omega) (by omega) (ih M' (by omega) (by omega) (by omega))

def loop (N k : ℕ) : ℂ := if (level k).1 then 1 else N

theorem cup_star_cup (k : ℕ) :
    (cup (N := N) k)ᴴ * cup k = loop N k • (1 : HomMat N (level k) (level k)) :=
  cup_conjTranspose_mul_cup k

theorem loop_ne_zero (hN : 0 < N) (k : ℕ) : loop N k ≠ 0 :=
  cupScalar_ne_zero hN k

def jones (k : ℕ) : HomMat N (level (k + 2)) (level (k + 2)) := cup k * (cup k)ᴴ

theorem jones_star (k : ℕ) : (jones (N := N) k)ᴴ = jones k := by
  rw [jones, conjTranspose_mul, conjTranspose_conjTranspose]

theorem strand_strand_cup {k : ℕ} {x : HomMat N (level k) (level k)}
    (hx : (level k).1 = true → DiagLast x) :
    addStrand (k + 1) (k + 1) (addStrand k k x) * cup k = cup k * x :=
  naturality_cup rfl hx

theorem cup_star_strand_strand {k : ℕ} {x : HomMat N (level k) (level k)}
    (hx : (level k).1 = true → DiagLast xᴴ) :
    (cup k)ᴴ * addStrand (k + 1) (k + 1) (addStrand k k x) = x * (cup k)ᴴ :=
  naturality_cup_star rfl hx

theorem jones_strand (k : ℕ) :
    (cup (N := N) (k + 1))ᴴ * addStrand (k + 1 + 1) (k + 1 + 1) (jones k) * cup (N := N) (k + 1) =
      (1 : HomMat N (level (k + 1)) (level (k + 1))) := by
  rw [jones, addStrand_mul (level_add_two_fst k) (level_add_two_fst k).symm, ← Matrix.mul_assoc,
    cup_zigzag_one k, Matrix.one_mul, cup_zigzag_two k]

theorem jones_strand_jones {k : ℕ} {y : HomMat N (level (k + 1)) (level (k + 1))}
    (hy : (level k).1 = true → DiagLast ((cup k)ᴴ * addStrand (k + 1) (k + 1) y * cup k)) :
    jones k * addStrand (k + 1) (k + 1) y * jones k =
      addStrand (k + 1) (k + 1) (addStrand k k ((cup k)ᴴ * addStrand (k + 1) (k + 1) y * cup k)) *
        jones k := by
  calc jones k * addStrand (k + 1) (k + 1) y * jones k
      = cup k * ((cup k)ᴴ * addStrand (k + 1) (k + 1) y * cup k) * (cup k)ᴴ := by
        simp only [jones, Matrix.mul_assoc]
    _ = _ := by rw [← strand_strand_cup hy, jones, Matrix.mul_assoc]

theorem addStrand_cup (M : ℕ) :
    addStrand M (M + 2) (cup (N := N) M) = addStrand (M + 2) (M + 2) (jones M) * cup (M + 1) := by
  rw [jones, addStrand_mul (level_add_two_fst M) (level_add_two_fst M).symm, Matrix.mul_assoc,
    cup_zigzag_two M, Matrix.mul_one]

theorem addLetter_jones (k : ℕ) : addLetter (k + 2) (k + 2) (jones (N := N) k) = jones (k + 2) := by
  rw [jones, addLetter_mul, addLetter_cup, addLetter_conjTranspose, addLetter_cup]
  rfl

theorem addLetter_strand {k : ℕ} (x : HomMat N (level (k + 1)) (level (k + 1))) :
    addLetter (k + 2) (k + 2) (addStrand (k + 1) (k + 1) x) =
      addStrand (k + 3) (k + 3) (addLetter (k + 1) (k + 1) x) :=
  addLetter_addStrand rfl x

def strand2 (K : ℕ) (Y : HomMat N (level K) (level K)) : HomMat N (level (K + 2)) (level (K + 2)) :=
  addStrand (K + 1) (K + 1) (addStrand K K Y)

theorem cup_mul_step {a K : ℕ} (Z : HomMat N (level (K + 2)) (level (K + 2)))
    {Y : HomMat N (level K) (level K)} (hY : (level K).1 = true → DiagLast Y)
    (η : HomMat N (level a) (level K)) :
    Z * cup K * (Y * η) = Z * strand2 K Y * (cup K * η : HomMat N (level a) (level (K + 2))) := by
  have h : strand2 K Y * cup K = cup K * Y := strand_strand_cup hY
  rw [Matrix.mul_assoc Z (strand2 K Y), ← Matrix.mul_assoc (strand2 K Y), h]
  simp only [Matrix.mul_assoc]

def eta (a : ℕ) : (M : ℕ) → HomMat N (level a) (level M)
  | 0 => if h : a = 0 then cast (by rw [h]) (1 : HomMat N (level a) (level a)) else 0
  | 1 => if h : a = 1 then cast (by rw [h]) (1 : HomMat N (level a) (level a)) else 0
  | M + 2 => if h : a = M + 2 then cast (by rw [h]) (1 : HomMat N (level a) (level a))
      else cup M * eta a M

theorem eta_self : ∀ a, eta (N := N) a a = 1
  | 0 => by simp [eta]
  | 1 => by simp [eta]
  | M + 2 => by simp [eta]

theorem eta_add_two {a M : ℕ} (h : a ≤ M) : eta (N := N) a (M + 2) = cup M * eta a M := by
  simp [eta, show a ≠ M + 2 by omega]

namespace Category

def basic (k : ℕ) (S : Submodule ℂ (HomMat N (level (k + 1)) (level (k + 1)))) :
    Submodule ℂ (HomMat N (level (k + 2)) (level (k + 2))) :=
  Submodule.span ℂ ({x | ∃ a ∈ S, x = addStrand (k + 1) (k + 1) a} ∪
    {x | ∃ a ∈ S, ∃ b ∈ S,
      x = addStrand (k + 1) (k + 1) a * jones k * addStrand (k + 1) (k + 1) b})

variable (C : Category N)

def tower (n : ℕ) : (r : ℕ) → Submodule ℂ (HomMat N (level r) (level r))
  | 0 => C.hom 0 0
  | 1 => C.hom 1 1
  | k + 2 => if k + 2 ≤ n then C.hom (k + 2) (k + 2) else basic k (tower n (k + 1))

theorem jones_mem (k : ℕ) : jones k ∈ C.hom (k + 2) (k + 2) :=
  C.mul_mem (level_add_two_fst k) (C.cup_mem k)
    (C.conjTranspose_mem (level_add_two_fst k).symm (C.cup_mem k))

theorem cap_mem_hom {k : ℕ} {X : HomMat N (level (k + 2)) (level (k + 2))}
    (hX : X ∈ C.hom (k + 2) (k + 2)) : (cup k)ᴴ * X * cup k ∈ C.hom k k :=
  C.mul_mem (level_add_two_fst k).symm
    (C.mul_mem rfl (C.conjTranspose_mem (level_add_two_fst k).symm (C.cup_mem k)) hX) (C.cup_mem k)

theorem good_le_basic (m : ℕ) : C.good m ≤ basic m (C.hom (m + 1) (m + 1)) := by
  refine sup_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨hu', eu⟩ := C.pullDown hu
    obtain ⟨hv', ev⟩ := C.pullDown hv
    generalize (cup (N := N) (m + 1))ᴴ * addStrand m (m + 2) u = u' at hu' eu
    generalize (cup (N := N) (m + 1))ᴴ * addStrand m (m + 2) v = v' at hv' ev
    subst eu ev
    refine Submodule.subset_span (Or.inr ⟨u', hu', v'ᴴ, C.conjTranspose_mem rfl hv', ?_⟩)
    rw [conjTranspose_mul, addStrand_conjTranspose rfl, jones]
    simp only [Matrix.mul_assoc]
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩)

variable {C} {n : ℕ}

theorem tower_of_le : ∀ {r : ℕ}, r ≤ n → C.tower n r = C.hom r r
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, h => by rw [tower, ite_eq_left h]

theorem tower_of_lt {k : ℕ} (h : n < k + 2) : C.tower n (k + 2) = basic k (C.tower n (k + 1)) := by
  rw [tower, ite_eq_right (by omega)]

theorem tower_le : ∀ r, C.tower n r ≤ C.hom r r
  | 0 => le_rfl
  | 1 => le_rfl
  | k + 2 => by
    by_cases h : k + 2 ≤ n
    · rw [tower_of_le h]
    · rw [tower_of_lt (by omega)]
      refine Submodule.span_le.2 ?_
      rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
      · exact C.addStrand_mem rfl (tower_le (k + 1) ha)
      · exact C.mul_mem rfl (C.mul_mem rfl (C.addStrand_mem rfl (tower_le (k + 1) ha))
          (C.jones_mem k)) (C.addStrand_mem rfl (tower_le (k + 1) hb))

theorem diagLast_tower {r : ℕ} {x : HomMat N (level r) (level r)} (hx : x ∈ C.tower n r) :
    (level r).1 = true → DiagLast x :=
  C.diagLast (tower_le r hx)

theorem one_mem_tower : ∀ r, (1 : HomMat N (level r) (level r)) ∈ C.tower n r
  | 0 => C.one_mem 0
  | 1 => C.one_mem 1
  | k + 2 => by
    by_cases h : k + 2 ≤ n
    · rw [tower_of_le h]
      exact C.one_mem _
    · rw [tower_of_lt (by omega)]
      exact Submodule.subset_span (Or.inl ⟨1, one_mem_tower (k + 1), (addStrand_one (k + 1)).symm⟩)

theorem addStrand_mem_tower {r : ℕ} {x : HomMat N (level r) (level r)} (hx : x ∈ C.tower n r) :
    addStrand r r x ∈ C.tower n (r + 1) := by
  rcases r with _ | k
  · exact C.addStrand_mem rfl (tower_le 0 hx)
  · show addStrand (k + 1) (k + 1) x ∈ C.tower n (k + 2)
    by_cases h : k + 2 ≤ n
    · rw [tower_of_le h]
      exact C.addStrand_mem rfl (tower_le _ hx)
    · rw [tower_of_lt (by omega)]
      exact Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩)

theorem jones_mem_tower (k : ℕ) : jones k ∈ C.tower n (k + 2) := by
  by_cases h : k + 2 ≤ n
  · rw [tower_of_le h]
    exact C.jones_mem k
  · rw [tower_of_lt (by omega)]
    refine Submodule.subset_span (Or.inr ⟨1, one_mem_tower _, 1, one_mem_tower _, ?_⟩)
    rw [addStrand_one, Matrix.one_mul, Matrix.mul_one]

theorem cap_strand_mem {k : ℕ}
    (hmul : ∀ x ∈ C.tower n k, ∀ y ∈ C.tower n k, x * y ∈ C.tower n k)
    {y : HomMat N (level (k + 1)) (level (k + 1))} (hy : y ∈ C.tower n (k + 1)) :
    (cup k)ᴴ * addStrand (k + 1) (k + 1) y * cup k ∈ C.tower n k := by
  rcases k with _ | j
  · exact C.cap_mem_hom (C.addStrand_mem rfl (show y ∈ C.hom 1 1 from hy))
  change y ∈ C.tower n (j + 2) at hy
  by_cases h : j + 2 ≤ n
  · rw [tower_of_le h] at hy
    rw [tower_of_le (by omega)]
    exact C.cap_mem_hom (C.addStrand_mem rfl hy)
  · rw [tower_of_lt (by omega)] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨z, hz, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · rw [Matrix.mul_assoc, strand_strand_cup (diagLast_tower hz), ← Matrix.mul_assoc, cup_star_cup,
          Matrix.smul_mul, Matrix.one_mul]
        exact Submodule.smul_mem _ _ hz
      · have e : (cup (N := N) (j + 1))ᴴ * (addStrand (j + 1 + 1) (j + 1 + 1) (addStrand (j + 1) (j + 1) a) *
            addStrand (j + 1 + 1) (j + 1 + 1) (jones j) *
            addStrand (j + 1 + 1) (j + 1 + 1) (addStrand (j + 1) (j + 1) b)) * cup (N := N) (j + 1) = a * b := by
          calc _ = ((cup (N := N) (j + 1))ᴴ * addStrand (j + 1 + 1) (j + 1 + 1) (addStrand (j + 1) (j + 1) a)) *
                addStrand (j + 1 + 1) (j + 1 + 1) (jones j) *
                (addStrand (j + 1 + 1) (j + 1 + 1) (addStrand (j + 1) (j + 1) b) * cup (N := N) (j + 1)) := by
                simp only [Matrix.mul_assoc]
            _ = a * ((cup (N := N) (j + 1))ᴴ * addStrand (j + 1 + 1) (j + 1 + 1) (jones j) *
                cup (N := N) (j + 1)) * b := by
                rw [cup_star_strand_strand (C.diagLast (C.conjTranspose_mem rfl (tower_le _ ha))),
                  strand_strand_cup (diagLast_tower hb)]
                simp only [Matrix.mul_assoc]
            _ = a * b := by rw [jones_strand, Matrix.mul_one]
        rw [addStrand_mul rfl rfl, addStrand_mul rfl rfl, e]
        exact hmul _ ha _ hb
    | zero => rw [addStrand_zero, Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ h1 h2 =>
      rw [addStrand_add, Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
    | smul c x _ h1 =>
      rw [addStrand_smul, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c h1

theorem cap_mem {k : ℕ} (hmul : ∀ x ∈ C.tower n k, ∀ y ∈ C.tower n k, x * y ∈ C.tower n k)
    {X : HomMat N (level (k + 2)) (level (k + 2))} (hX : X ∈ C.tower n (k + 2)) :
    (cup k)ᴴ * X * cup k ∈ C.tower n k := by
  by_cases h : k + 2 ≤ n
  · rw [tower_of_le h] at hX
    rw [tower_of_le (by omega)]
    exact C.cap_mem_hom hX
  · rw [tower_of_lt (by omega)] at hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact cap_strand_mem hmul ha
      · have e : (cup k)ᴴ * (addStrand (k + 1) (k + 1) a * jones k * addStrand (k + 1) (k + 1) b) *
            cup k = ((cup k)ᴴ * addStrand (k + 1) (k + 1) a * cup k) *
              ((cup k)ᴴ * addStrand (k + 1) (k + 1) b * cup k) := by
          simp only [jones, Matrix.mul_assoc]
        rw [e]
        exact hmul _ (cap_strand_mem hmul ha) _ (cap_strand_mem hmul hb)
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ h1 h2 => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
    | smul c x _ h1 => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c h1

theorem mul_mem_tower : ∀ (r : ℕ) {x y : HomMat N (level r) (level r)},
    x ∈ C.tower n r → y ∈ C.tower n r → x * y ∈ C.tower n r
  | 0, _, _, hx, hy => C.mul_mem rfl hx hy
  | 1, _, _, hx, hy => C.mul_mem rfl hx hy
  | k + 2, x, y, hx, hy => by
    by_cases h : k + 2 ≤ n
    · rw [tower_of_le h] at hx hy ⊢
      exact C.mul_mem rfl hx hy
    · have hm1 : ∀ a ∈ C.tower n (k + 1), ∀ b ∈ C.tower n (k + 1), a * b ∈ C.tower n (k + 1) :=
        fun a ha b hb => mul_mem_tower (k + 1) ha hb
      have hm0 : ∀ a ∈ C.tower n k, ∀ b ∈ C.tower n k, a * b ∈ C.tower n k :=
        fun a ha b hb => mul_mem_tower k ha hb
      rw [tower_of_lt (by omega)] at hx hy ⊢
      refine mul_mem_span (fun u hu v hv => ?_) hx hy
      rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ <;>
        rcases hv with ⟨c, hc, rfl⟩ | ⟨c, hc, d, hd, rfl⟩
      · exact Submodule.subset_span (Or.inl ⟨a * c, hm1 a ha c hc, (addStrand_mul rfl rfl a c).symm⟩)
      · refine Submodule.subset_span (Or.inr ⟨a * c, hm1 a ha c hc, d, hd, ?_⟩)
        rw [addStrand_mul rfl rfl a c]
        simp only [Matrix.mul_assoc]
      · refine Submodule.subset_span (Or.inr ⟨a, ha, b * c, hm1 b hb c hc, ?_⟩)
        rw [addStrand_mul rfl rfl b c]
        simp only [Matrix.mul_assoc]
      · have hz := cap_strand_mem hm0 (hm1 b hb c hc)
        refine Submodule.subset_span (Or.inr ⟨a * addStrand k k
          ((cup k)ᴴ * addStrand (k + 1) (k + 1) (b * c) * cup k),
          hm1 _ ha _ (addStrand_mem_tower hz), d, hd, ?_⟩)
        calc addStrand (k + 1) (k + 1) a * jones k * addStrand (k + 1) (k + 1) b *
              (addStrand (k + 1) (k + 1) c * jones k * addStrand (k + 1) (k + 1) d)
            = addStrand (k + 1) (k + 1) a * (jones k * addStrand (k + 1) (k + 1) (b * c) * jones k) *
                addStrand (k + 1) (k + 1) d := by
              rw [addStrand_mul rfl rfl b c]
              simp only [Matrix.mul_assoc]
          _ = _ := by
              rw [jones_strand_jones (diagLast_tower hz), addStrand_mul rfl rfl a]
              simp only [Matrix.mul_assoc]

theorem star_mem_tower : ∀ (r : ℕ) {x : HomMat N (level r) (level r)},
    x ∈ C.tower n r → xᴴ ∈ C.tower n r
  | 0, _, hx => C.conjTranspose_mem rfl hx
  | 1, _, hx => C.conjTranspose_mem rfl hx
  | k + 2, x, hx => by
    by_cases h : k + 2 ≤ n
    · rw [tower_of_le h] at hx ⊢
      exact C.conjTranspose_mem rfl hx
    · rw [tower_of_lt (by omega)] at hx ⊢
      refine conjTranspose_mem_span (fun u hu => ?_) hx
      rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · exact Submodule.subset_span
          (Or.inl ⟨aᴴ, star_mem_tower (k + 1) ha, (addStrand_conjTranspose rfl a).symm⟩)
      · refine Submodule.subset_span
          (Or.inr ⟨bᴴ, star_mem_tower (k + 1) hb, aᴴ, star_mem_tower (k + 1) ha, ?_⟩)
        rw [addStrand_conjTranspose rfl, addStrand_conjTranspose rfl]
        simp only [conjTranspose_mul, jones_star, Matrix.mul_assoc]

theorem cap_mem' {k : ℕ} {X : HomMat N (level (k + 2)) (level (k + 2))}
    (hX : X ∈ C.tower n (k + 2)) : (cup k)ᴴ * X * cup k ∈ C.tower n k :=
  cap_mem (fun _ ha _ hb => mul_mem_tower k ha hb) hX

section Jelly

variable (hn : 1 ≤ n) (h1 : C.hom (n + 1) (n + 1) ≤ C.tower n (n + 1))
  (h2 : C.hom (n + 2) (n + 2) ≤ C.tower n (n + 2))

include h1 h2

theorem hom_le_tower {r : ℕ} (hr : r ≤ n + 2) : C.hom r r ≤ C.tower n r := by
  rcases Nat.lt_or_ge n r with h | h
  · rcases (show r = n + 1 ∨ r = n + 2 by omega) with rfl | rfl
    · exact h1
    · exact h2
  · exact (tower_of_le h).ge

theorem tower_eq {r : ℕ} (hr : r ≤ n + 2) : C.tower n r = C.hom r r :=
  le_antisymm (tower_le r) (hom_le_tower h1 h2 hr)

include hn in
theorem addLetter_mem_tower (r : ℕ) :
    ∀ {x : HomMat N (level r) (level r)}, x ∈ C.tower n r → addLetter r r x ∈ C.tower n (r + 2) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x hx
    by_cases h : r ≤ n
    · rw [tower_of_le h] at hx
      exact hom_le_tower h1 h2 (by omega) (C.addLetter_mem hx)
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := by
        rcases r with _ | _ | k
        · exact absurd (Nat.zero_le n) h
        · exact absurd hn h
        · exact ⟨k, rfl⟩
      rw [tower_of_lt (by omega)] at hx
      rw [tower_of_lt (k := k + 2) (by omega)]
      refine map_mem_span (letterLin (k + 2) (k + 2)) (fun u hu => ?_) hx
      rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
      · show addLetter (k + 2) (k + 2) (addStrand (k + 1) (k + 1) a) ∈ _
        rw [addLetter_strand]
        exact Submodule.subset_span (Or.inl ⟨_, ih (k + 1) (by omega) ha, rfl⟩)
      · show addLetter (k + 2) (k + 2)
          (addStrand (k + 1) (k + 1) a * jones k * addStrand (k + 1) (k + 1) b) ∈ _
        rw [addLetter_mul, addLetter_mul, addLetter_strand, addLetter_strand, addLetter_jones]
        exact Submodule.subset_span
          (Or.inr ⟨_, ih (k + 1) (by omega) ha, _, ih (k + 1) (by omega) hb, rfl⟩)

end Jelly

theorem eta_mem {a : ℕ} : ∀ M, a ≤ M → M % 2 = a % 2 → eta a M ∈ C.hom a M :=
  two_step_induction (by rw [eta_self]; exact C.one_mem a) fun M hM hpar ih => by
    rw [eta_add_two hM]
    exact C.mul_mem (level_fst_eq_iff.2 hpar.symm) (C.cup_mem M) ih

theorem eta_mul_star_mem {a : ℕ} :
    ∀ M, a ≤ M → M % 2 = a % 2 → eta a M * (eta a M)ᴴ ∈ C.tower n M :=
  two_step_induction (by rw [eta_self, conjTranspose_one, Matrix.mul_one]; exact one_mem_tower a)
    fun M hM _ ih => by
      have e : eta (N := N) a (M + 2) * (eta a (M + 2))ᴴ =
          addStrand (M + 1) (M + 1) (addStrand M M (eta a M * (eta a M)ᴴ)) * jones M := by
        calc eta a (M + 2) * (eta a (M + 2))ᴴ = cup M * (eta a M * (eta a M)ᴴ) * (cup M)ᴴ := by
              rw [eta_add_two hM, conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [← strand_strand_cup (diagLast_tower ih), jones, Matrix.mul_assoc]
      rw [e]
      exact mul_mem_tower (M + 2) (addStrand_mem_tower (addStrand_mem_tower ih)) (jones_mem_tower M)

theorem eta_star_mul_mem {a : ℕ} :
    ∀ M, a ≤ M → M % 2 = a % 2 → ∀ X ∈ C.tower n M, (eta a M)ᴴ * X * eta a M ∈ C.tower n a :=
  two_step_induction (fun X hX => by rw [eta_self, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]; exact hX)
    fun M hM _ ih X hX => by
      have e : (eta (N := N) a (M + 2))ᴴ * X * eta a (M + 2) =
          (eta a M)ᴴ * ((cup M)ᴴ * X * cup M) * eta a M := by
        rw [eta_add_two hM, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [e]
      exact ih _ (cap_mem' hX)

theorem lift_eq (hN : 0 < N) {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) {X : HomMat N (level M) (level M)}
    (hX : (level M).1 = true → DiagLast X) :
    (eta b (M + 2))ᴴ * ((loop N M)⁻¹ • addStrand (M + 1) (M + 1) (addStrand M M X)) * eta a (M + 2) =
      (eta b M)ᴴ * X * eta a M := by
  have e : (cup M)ᴴ * (addStrand (M + 1) (M + 1) (addStrand M M X) * cup M) = loop N M • X := by
    rw [strand_strand_cup hX, ← Matrix.mul_assoc, cup_star_cup, Matrix.smul_mul, Matrix.one_mul]
  rw [eta_add_two ha, eta_add_two hb, conjTranspose_mul]
  calc _ = (loop N M)⁻¹ • ((eta b M)ᴴ *
        ((cup M)ᴴ * (addStrand (M + 1) (M + 1) (addStrand M M X) * cup M)) * eta a M) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [e, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          inv_mul_cancel₀ (loop_ne_zero hN M), one_smul]

theorem exists_lift (hN : 0 < N) {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M)
    {X : HomMat N (level M) (level M)} (hX : X ∈ C.tower n M) :
    ∀ M', M ≤ M' → M' % 2 = M % 2 → ∃ X' ∈ C.tower n M',
      (eta b M)ᴴ * X * eta a M = (eta b M')ᴴ * X' * eta a M' :=
  two_step_induction ⟨X, hX, rfl⟩ fun M' hM' _ ⟨X', hX', e⟩ =>
    ⟨(loop N M')⁻¹ • addStrand (M' + 1) (M' + 1) (addStrand M' M' X'),
      Submodule.smul_mem _ _ (addStrand_mem_tower (addStrand_mem_tower hX')),
      by rw [e, lift_eq hN (by omega) (by omega) (diagLast_tower hX')]⟩

theorem addStrand_eta {a : ℕ} : ∀ M, a ≤ M → M % 2 = a % 2 →
    ∃ Y ∈ C.tower n (M + 1), addStrand a M (eta a M) = Y * eta (a + 1) (M + 1) :=
  two_step_induction ⟨1, one_mem_tower _, by rw [eta_self, eta_self, addStrand_one, Matrix.one_mul]⟩
    fun M hM hpar ⟨Y, hY, e⟩ => by
      refine ⟨_, mul_mem_tower _ (addStrand_mem_tower (jones_mem_tower M))
        (addStrand_mem_tower (addStrand_mem_tower hY)), ?_⟩
      rw [eta_add_two hM, addStrand_mul (level_fst_eq_iff.2 hpar.symm) (level_add_two_fst M).symm,
        addStrand_cup, e, show eta (N := N) (a + 1) (M + 2 + 1) = cup (M + 1) * eta (a + 1) (M + 1) from
          eta_add_two (by omega)]
      exact cup_mul_step _ (diagLast_tower hY) _

theorem addLetter_eta {a : ℕ} :
    ∀ M, a ≤ M → M % 2 = a % 2 → addLetter a M (eta (N := N) a M) = eta (a + 2) (M + 2) :=
  two_step_induction (by rw [eta_self, eta_self, addLetter_one]) fun M hM _ ih => by
    rw [eta_add_two hM, addLetter_mul, addLetter_cup, ih, eta_add_two (show a + 2 ≤ M + 2 by omega)]

variable (C n) in
def rectGens (a b : ℕ) : Set (HomMat N (level a) (level b)) :=
  {x | ∃ M, a ≤ M ∧ b ≤ M ∧ M % 2 = a % 2 ∧ M % 2 = b % 2 ∧
    ∃ X ∈ C.tower n M, x = (eta b M)ᴴ * X * eta a M}

theorem rect_le {a b : ℕ} : Submodule.span ℂ (C.rectGens n a b) ≤ C.hom a b := by
  refine Submodule.span_le.2 fun x hx => ?_
  obtain ⟨M, ha, hb, pa, pb, X, hX, rfl⟩ := hx
  exact C.mul_mem (level_fst_eq_iff.2 pa.symm)
      (C.mul_mem rfl (C.conjTranspose_mem (level_fst_eq_iff.2 pb.symm) (eta_mem M hb pb))
        (tower_le M hX)) (eta_mem M ha pa)

theorem rect_mul (hN : 0 < N) {a b c : ℕ} {x : HomMat N (level b) (level c)}
    {y : HomMat N (level a) (level b)} (hx : x ∈ Submodule.span ℂ (C.rectGens n b c))
    (hy : y ∈ Submodule.span ℂ (C.rectGens n a b)) : x * y ∈ Submodule.span ℂ (C.rectGens n a c) := by
  refine mul_mem_span (fun u hu v hv => ?_) hx hy
  obtain ⟨M₁, hb₁, hc₁, pb₁, pc₁, X, hX, rfl⟩ := hu
  obtain ⟨M₂, ha₂, hb₂, pa₂, pb₂, Y, hY, rfl⟩ := hv
  obtain ⟨X', hX', eX⟩ := exists_lift hN hb₁ hc₁ hX (max M₁ M₂) (le_max_left _ _) (by omega)
  obtain ⟨Y', hY', eY⟩ := exists_lift hN ha₂ hb₂ hY (max M₁ M₂) (le_max_right _ _) (by omega)
  refine Submodule.subset_span ⟨max M₁ M₂, by omega, by omega, by omega, by omega,
    X' * (eta b (max M₁ M₂) * (eta b (max M₁ M₂))ᴴ) * Y', mul_mem_tower _ (mul_mem_tower _ hX'
      (eta_mul_star_mem _ (by omega) (by omega))) hY', ?_⟩
  rw [eX, eY]
  simp only [Matrix.mul_assoc]

theorem rect_star {a b : ℕ} {x : HomMat N (level a) (level b)}
    (hx : x ∈ Submodule.span ℂ (C.rectGens n a b)) : xᴴ ∈ Submodule.span ℂ (C.rectGens n b a) :=
  conjTranspose_mem_span (fun u hu => by
    obtain ⟨M, ha, hb, pa, pb, X, hX, rfl⟩ := hu
    refine Submodule.subset_span ⟨M, hb, ha, pb, pa, Xᴴ, star_mem_tower M hX, ?_⟩
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]) hx

theorem rect_addStrand {a b : ℕ} {x : HomMat N (level a) (level b)}
    (hx : x ∈ Submodule.span ℂ (C.rectGens n a b)) :
    addStrand a b x ∈ Submodule.span ℂ (C.rectGens n (a + 1) (b + 1)) := by
  refine map_mem_span (strandLin a b) (fun u hu => ?_) hx
  obtain ⟨M, ha, hb, pa, pb, X, hX, rfl⟩ := hu
  show addStrand a b _ ∈ _
  obtain ⟨Ya, hYa, ea⟩ := addStrand_eta (C := C) (n := n) M ha pa
  obtain ⟨Yb, hYb, eb⟩ := addStrand_eta (C := C) (n := n) M hb pb
  refine Submodule.subset_span ⟨M + 1, by omega, by omega, by omega, by omega,
    Ybᴴ * addStrand M M X * Ya, mul_mem_tower _ (mul_mem_tower _ (star_mem_tower _ hYb)
      (addStrand_mem_tower hX)) hYa, ?_⟩
  rw [addStrand_mul (level_fst_eq_iff.2 pa.symm) (level_fst_eq_iff.2 pb),
    addStrand_mul rfl (level_fst_eq_iff.2 pb), addStrand_conjTranspose (level_fst_eq_iff.2 pb.symm),
    ea, eb, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem rect_addLetter (hn : 1 ≤ n) (h1 : C.hom (n + 1) (n + 1) ≤ C.tower n (n + 1))
    (h2 : C.hom (n + 2) (n + 2) ≤ C.tower n (n + 2)) {a b : ℕ} {x : HomMat N (level a) (level b)}
    (hx : x ∈ Submodule.span ℂ (C.rectGens n a b)) :
    addLetter a b x ∈ Submodule.span ℂ (C.rectGens n (a + 2) (b + 2)) := by
  refine map_mem_span (letterLin a b) (fun u hu => ?_) hx
  obtain ⟨M, ha, hb, pa, pb, X, hX, rfl⟩ := hu
  show addLetter a b _ ∈ _
  refine Submodule.subset_span ⟨M + 2, by omega, by omega, by omega, by omega,
    addLetter M M X, addLetter_mem_tower hn h1 h2 M hX, ?_⟩
  rw [addLetter_mul, addLetter_mul, addLetter_conjTranspose, addLetter_eta M ha pa,
    addLetter_eta M hb pb]

variable (C n) in
def jelly (hN : 0 < N) (hn : 1 ≤ n) (h1 : C.hom (n + 1) (n + 1) ≤ C.tower n (n + 1))
    (h2 : C.hom (n + 2) (n + 2) ≤ C.tower n (n + 2)) : Category N where
  hom a b := Submodule.span ℂ (C.rectGens n a b)
  diagLast hx := C.diagLast (rect_le hx)
  mul_mem _ hx hy := rect_mul hN hx hy
  conjTranspose_mem _ hx := rect_star hx
  one_mem a := Submodule.subset_span ⟨a, le_rfl, le_rfl, rfl, rfl, 1, one_mem_tower a, by
    rw [eta_self, conjTranspose_one, Matrix.mul_one, Matrix.mul_one]⟩
  addStrand_mem _ hx := rect_addStrand hx
  cup_mem a := Submodule.subset_span ⟨a + 2, by omega, le_rfl, by omega, rfl, 1, one_mem_tower _, by
    rw [eta_self, eta_add_two le_rfl, eta_self, conjTranspose_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]⟩
  addLetter_mem hx := rect_addLetter hn h1 h2 hx

section Assembly

variable (hN : 0 < N) (hn : 1 ≤ n) (h1 : C.hom (n + 1) (n + 1) ≤ C.tower n (n + 1))
  (h2 : C.hom (n + 2) (n + 2) ≤ C.tower n (n + 2))

theorem jelly_hom_self (r : ℕ) : (C.jelly n hN hn h1 h2).hom r r = C.tower n r := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) fun x hx => Submodule.subset_span
    ⟨r, le_rfl, le_rfl, rfl, rfl, x, hx, by rw [eta_self, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
  obtain ⟨M, ha, -, pa, -, X, hX, rfl⟩ := hx
  exact eta_star_mul_mem M ha pa X hX

theorem walks_jelly {j : ℕ} (hj : j ≤ n + 2) :
    (C.jelly n hN hn h1 h2).principalGraph.walks (2 * j) (C.jelly n hN hn h1 h2).principalGraph.root
      (C.jelly n hN hn h1 h2).principalGraph.root =
      C.principalGraph.walks (2 * j) C.principalGraph.root C.principalGraph.root := by
  rw [walks_eq_finrank, walks_eq_finrank, jelly_hom_self, tower_eq h1 h2 hj]

theorem isStable_jelly {m : ℕ} (hm : n < m + 2) :
    (C.jelly n hN hn h1 h2).principalGraph.IsStable (m + 1) := by
  refine isStable_of_good fun X hX => ?_
  rw [jelly_hom_self, tower_of_lt hm] at hX
  have hD : ∀ {a : HomMat N (level (m + 1)) (level (m + 1))}, a ∈ C.tower n (m + 1) →
      a ∈ (C.jelly n hN hn h1 h2).hom (m + 1) (m + 1) := fun ha => by rw [jelly_hom_self]; exact ha
  refine (Submodule.span_le (p := (C.jelly n hN hn h1 h2).good m)).2 ?_ hX
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩)
  · exact Submodule.mem_sup_right ⟨a, hD ha, rfl⟩
  · refine Submodule.mem_sup_left (Submodule.subset_span ⟨addStrand (m + 1) (m + 1) a * cup m,
      (C.jelly n hN hn h1 h2).mul_mem (level_add_two_fst m).symm
        ((C.jelly n hN hn h1 h2).addStrand_mem rfl (hD ha)) ((C.jelly n hN hn h1 h2).cup_mem m),
      addStrand (m + 1) (m + 1) bᴴ * cup m, (C.jelly n hN hn h1 h2).mul_mem (level_add_two_fst m).symm
        ((C.jelly n hN hn h1 h2).addStrand_mem rfl (hD (star_mem_tower _ hb)))
        ((C.jelly n hN hn h1 h2).cup_mem m), ?_⟩)
    rw [conjTranspose_mul, ← addStrand_conjTranspose rfl, conjTranspose_conjTranspose, jones]
    simp only [Matrix.mul_assoc]

end Assembly

theorem finite_of_le (hN : 0 < N) {D : Category N} (hle : ∀ m, D.hom m (m + 2) ≤ C.hom m (m + 2))
    (hD : Finite D.V) : Finite C.V := by
  have := Fintype.ofFinite D.V
  obtain ⟨B, hB⟩ : ∃ B, ∀ v, D.depth v ≤ B := ⟨_, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  obtain ⟨P, hP⟩ := exists_decomposition_one (C := D) (B + 2)
  have h1 : (1 : HomMat N (level (B + 2)) (level (B + 2))) ∈ C.lower B := by
    rw [← hP.2.2]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hdep := hB (D.cls ⟨B + 2, p, hP.1 p hp⟩)
    refine Submodule.span_mono ?_ (mem_lower_of_depth_lt hN (hP.1 p hp) (by omega))
    rintro x ⟨u, hu, v, hv, e⟩
    exact ⟨u, hle B hu, v, hle B hv, e⟩
  refine RootedGraph.finite_of_depth_lt (Γ := C.principalGraph) (d := B + 2) fun v => ?_
  by_contra hv
  obtain ⟨w, hw⟩ := RootedGraph.exists_depth_eq (Γ := C.principalGraph) (v := v) (k := B + 2)
    (by omega)
  obtain ⟨⟨r, p, hp⟩, hr, hc⟩ := C.exists_rep w
  change r = C.depth w at hr
  change C.depth w = B + 2 at hw
  obtain rfl : r = B + 2 := hr.trans hw
  have hnew : C.depth (C.cls ⟨B + 2, p, hp⟩) = B + 2 := by rw [hc]; exact hw
  have h0 := (lower_eq_zero_of_new hp hnew h1).1
  rw [Matrix.mul_one] at h0
  exact hp.ne_zero h0

variable (C) in
theorem bigelowPenneys_2014_stability (hN : 0 < N) :
    Infinite C.principalGraph.V → C.principalGraph.IsPath 6 → ∀ d, ¬ C.principalGraph.IsPath (d + 2) →
      ¬ (C.principalGraph.IsStable (d + 1) ∧ C.principalGraph.IsStable (d + 2)) := by
  rintro hinf hpath d hnp ⟨hs1, hs2⟩
  by_cases hd : d + 2 ≤ 6
  · exact hnp (hpath.mono hd)
  have hn : 1 ≤ d + 1 := by omega
  have h1 : C.hom (d + 1 + 1) (d + 1 + 1) ≤ C.tower (d + 1) (d + 1 + 1) := by
    show C.hom (d + 2) (d + 2) ≤ C.tower (d + 1) (d + 2)
    rw [tower_of_lt (by omega), tower_of_le le_rfl]
    exact fun X hX => C.good_le_basic d (good_of_isStable hN hs1 hX)
  have h2 : C.hom (d + 1 + 2) (d + 1 + 2) ≤ C.tower (d + 1) (d + 1 + 2) := by
    show C.hom (d + 1 + 2) (d + 1 + 2) ≤ C.tower (d + 1) (d + 1 + 2)
    rw [tower_of_lt (k := d + 1) (by omega), le_antisymm (tower_le _) h1]
    exact fun X hX => C.good_le_basic (d + 1) (good_of_isStable hN hs2 hX)
  have hDpath : (C.jelly (d + 1) hN hn h1 h2).principalGraph.IsPath 6 :=
    RootedGraph.isPath_of_walks (fun j hj => (walks_jelly hN hn h1 h2 (by omega)).symm) hpath
  by_cases hfin : Finite (C.jelly (d + 1) hN hn h1 h2).V
  · have := finite_of_le hN (fun _ => rect_le) hfin
    exact not_finite C.V
  · have hst : ∀ m, d + 1 ≤ m → (C.jelly (d + 1) hN hn h1 h2).principalGraph.IsStable m := by
      intro m hm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact isStable_jelly hN hn h1 h2 (by omega)
    exact hnp (RootedGraph.isPath_of_walks (fun j hj => walks_jelly hN hn h1 h2 (by omega))
      ((C.jelly (d + 1) hN hn h1 h2).popa_1995_tail hDpath hst (not_finite_iff_infinite.1 hfin) (d + 2)))

end Category

end MaxQSub.General
