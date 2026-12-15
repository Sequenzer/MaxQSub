import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace MaxQSub.General

structure RootedGraph where
  V : Type
  root : V
  edges : V → V → ℕ
  depth : V → ℕ
  edges_symm : ∀ v w, edges v w = edges w v
  locallyFinite : ∀ v, {w | edges v w ≠ 0}.Finite
  depth_eq_zero : ∀ v, depth v = 0 ↔ v = root
  depth_step : ∀ v w, edges v w ≠ 0 → depth w = depth v + 1 ∨ depth v = depth w + 1
  exists_parent : ∀ v, v ≠ root → ∃ w, edges w v ≠ 0 ∧ depth v = depth w + 1

namespace RootedGraph

variable (Γ : RootedGraph)

noncomputable def walks : ℕ → Γ.V → Γ.V → ℕ
  | 0, v, w => open scoped Classical in if v = w then 1 else 0
  | r + 1, v, w => ∑ᶠ t, Γ.edges v t * walks r t w

def IsPath (n : ℕ) : Prop :=
  (∀ j ≤ n, ∃! v, Γ.depth v = j) ∧
    ∀ v w, Γ.depth w = Γ.depth v + 1 → Γ.depth w ≤ n → Γ.edges v w = 1

def IsStable (d : ℕ) : Prop :=
  ∀ v w, Γ.depth v = d → Γ.depth w = d + 1 → Γ.edges v w ≠ 0 → Γ.edges v w = 1 ∧
    (∀ w', Γ.depth w' = d + 1 → Γ.edges v w' ≠ 0 → w' = w) ∧
    ∀ v', Γ.depth v' = d → Γ.edges v' w ≠ 0 → v' = v

open scoped Classical

noncomputable def nbr (v : Γ.V) : Finset Γ.V := (Γ.locallyFinite v).toFinset

noncomputable def reach : ℕ → Γ.V → Finset Γ.V
  | 0, v => {v}
  | r + 1, v => (Γ.nbr v).biUnion (reach r)

variable {Γ}

theorem mem_nbr {v w : Γ.V} : w ∈ Γ.nbr v ↔ Γ.edges v w ≠ 0 := Set.Finite.mem_toFinset _

theorem walks_succ (r : ℕ) (v w : Γ.V) :
    Γ.walks (r + 1) v w = ∑ t ∈ Γ.nbr v, Γ.edges v t * Γ.walks r t w := by
  rw [walks, finsum_eq_sum_of_support_subset]
  intro t ht
  exact mem_nbr.2 (left_ne_zero_of_mul (Function.mem_support.1 ht))

theorem walks_zero (v w : Γ.V) : Γ.walks 0 v w = if v = w then 1 else 0 := by
  rw [walks]

theorem walks_eq_zero {r : ℕ} {v w : Γ.V} (hw : w ∉ Γ.reach r v) : Γ.walks r v w = 0 := by
  induction r generalizing v with
  | zero =>
    rw [walks_zero, ite_eq_right_iff]
    rintro rfl
    exact absurd (Finset.mem_singleton_self _) hw
  | succ r ih =>
    rw [walks_succ]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [ih fun h => hw (Finset.mem_biUnion.2 ⟨t, ht, h⟩), mul_zero]

theorem mem_reach {r : ℕ} {v w : Γ.V} (hw : Γ.walks r v w ≠ 0) : w ∈ Γ.reach r v := by
  by_contra h
  exact hw (walks_eq_zero h)

theorem walks_one (v w : Γ.V) : Γ.walks 1 v w = Γ.edges v w := by
  rw [walks_succ]
  simp only [walks_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (not_not.1 (mt mem_nbr.2 h)).symm

theorem walks_add (a b : ℕ) (u w : Γ.V) :
    Γ.walks (a + b) u w = ∑ t ∈ Γ.reach a u, Γ.walks a u t * Γ.walks b t w := by
  induction a generalizing u with
  | zero => simp [reach, walks_zero]
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega, walks_succ]
    simp_rw [ih, Finset.mul_sum, walks_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    refine (Finset.sum_subset (fun t ht => Finset.mem_biUnion.2 ⟨s, hs, ht⟩) fun t _ ht => ?_).trans ?_
    · rw [walks_eq_zero ht, zero_mul, mul_zero]
    · exact Finset.sum_congr rfl fun t _ => by ring

theorem walks_symm (r : ℕ) (v w : Γ.V) : Γ.walks r v w = Γ.walks r w v := by
  induction r generalizing v w with
  | zero => simp [walks_zero, eq_comm]
  | succ r ih =>
    rw [walks_succ, walks_add r 1]
    have h1 := Finset.sum_subset (Finset.subset_union_left (s₂ := Γ.reach r w))
      (f := fun t => Γ.edges v t * Γ.walks r t w)
      fun t _ ht => by rw [not_not.1 (mt mem_nbr.2 ht), zero_mul]
    have h2 := Finset.sum_subset (Finset.subset_union_right (s₁ := Γ.nbr v))
      (f := fun t => Γ.walks r w t * Γ.walks 1 t v) fun t _ ht => by rw [walks_eq_zero ht, zero_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih, walks_one, Γ.edges_symm, mul_comm]

theorem walks_succ_last (r : ℕ) (u w : Γ.V) :
    Γ.walks (r + 1) u w = ∑ t ∈ Γ.nbr w, Γ.walks r u t * Γ.edges t w := by
  rw [walks_symm, walks_succ]
  exact Finset.sum_congr rfl fun t _ => by rw [walks_symm, Γ.edges_symm, mul_comm]

end RootedGraph

namespace RootedGraph

open scoped Classical

variable {Γ : RootedGraph}

theorem walks_two_mul (r : ℕ) (u : Γ.V) :
    Γ.walks (2 * r) u u = ∑ t ∈ Γ.reach r u, Γ.walks r u t ^ 2 := by
  rw [two_mul, walks_add]
  exact Finset.sum_congr rfl fun t _ => by rw [walks_symm r t u, sq]

theorem walks_sq_le (r : ℕ) (u w : Γ.V) : Γ.walks r u w ^ 2 ≤ Γ.walks (2 * r) u u := by
  rw [walks_two_mul]
  by_cases hw : w ∈ Γ.reach r u
  · exact Finset.single_le_sum (f := fun t => Γ.walks r u t ^ 2) (fun _ _ => Nat.zero_le _) hw
  · rw [walks_eq_zero hw]
    exact Nat.zero_le _

theorem depth_of_mem_nbr {v w : Γ.V} (hw : w ∈ Γ.nbr v) :
    Γ.depth w = Γ.depth v + 1 ∨ Γ.depth v = Γ.depth w + 1 :=
  Γ.depth_step v w (mem_nbr.1 hw)

theorem depth_le_of_mem_reach {r : ℕ} {v w : Γ.V} (hw : w ∈ Γ.reach r v) :
    Γ.depth w ≤ Γ.depth v + r := by
  induction r generalizing v with
  | zero =>
    obtain rfl : w = v := Finset.mem_singleton.1 hw
    omega
  | succ r ih =>
    obtain ⟨t, ht, hwt⟩ := Finset.mem_biUnion.1 hw
    have := ih hwt
    rcases depth_of_mem_nbr ht with h | h <;> omega

theorem depth_root : Γ.depth Γ.root = 0 := (Γ.depth_eq_zero _).2 rfl

theorem walks_eq_zero_of_depth {r : ℕ} {w : Γ.V} (hw : r < Γ.depth w) : Γ.walks r Γ.root w = 0 :=
  walks_eq_zero fun h => by have := depth_le_of_mem_reach h; rw [depth_root] at this; omega

theorem sum_nbr_split {R : Type*} [AddCommMonoid R] (f : Γ.V → R) (w : Γ.V) : ∑ t ∈ Γ.nbr w, f t =
    ∑ t ∈ (Γ.nbr w).filter (fun t => Γ.depth t + 1 = Γ.depth w), f t +
      ∑ t ∈ (Γ.nbr w).filter (fun t => Γ.depth t = Γ.depth w + 1), f t := by
  rw [← Finset.sum_filter_add_sum_filter_not (Γ.nbr w) (fun t => Γ.depth t + 1 = Γ.depth w)]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun t ht => ?_) fun _ _ => rfl
  rcases depth_of_mem_nbr ht with h | h <;> omega

def line : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 1 else 0
  | r + 1, 0 => line r 1
  | r + 1, j + 1 => line r j + line r (j + 2)

theorem line_eq_zero {r j : ℕ} (h : r < j) : line r j = 0 := by
  induction r generalizing j with
  | zero => simp [line]; omega
  | succ r ih =>
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [line, ih (by omega), ih (by omega)]

theorem line_self (r : ℕ) : line r r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [line, ih, line_eq_zero (by omega)]

theorem line_choose (r : ℕ) : ∀ j u, r + j = 2 * u →
    (line r j : ℤ) = r.choose u - r.choose (u + 1) := by
  induction r with
  | zero =>
    intro j u h
    rcases u with _ | u
    · obtain rfl : j = 0 := by omega
      simp [line]
    · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < u + 1), Nat.choose_eq_zero_of_lt (by omega : 0 < u + 1 + 1)]
      simp [line]
      omega
  | succ r ih =>
    intro j u h
    rcases j with _ | j
    · obtain ⟨u, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
      obtain rfl : r = 2 * u + 1 := by omega
      have e1 : (2 * u + 1 + 1).choose (u + 1) = (2 * u + 1).choose u + (2 * u + 1).choose (u + 1) :=
        Nat.choose_succ_succ' _ _
      have e2 : (2 * u + 1 + 1).choose (u + 1 + 1) =
          (2 * u + 1).choose (u + 1) + (2 * u + 1).choose (u + 1 + 1) := Nat.choose_succ_succ' _ _
      have e3 : ((2 * u + 1).choose (u + 1) : ℤ) = (2 * u + 1).choose u := by
        exact_mod_cast Nat.choose_symm_half u
      rw [line, ih 1 (u + 1) (by omega), e1, e2]
      push_cast
      linear_combination e3
    · obtain ⟨u, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
      have e1 : (r + 1).choose (u + 1) = r.choose u + r.choose (u + 1) := Nat.choose_succ_succ' _ _
      have e2 : (r + 1).choose (u + 1 + 1) = r.choose (u + 1) + r.choose (u + 1 + 1) :=
        Nat.choose_succ_succ' _ _
      rw [line, Nat.cast_add, ih j u (by omega), ih (j + 2) (u + 1) (by omega), e1, e2]
      push_cast
      ring

theorem line_catalan (m : ℕ) : line (2 * m) 0 = catalan m := by
  have h := line_choose (2 * m) 0 m (by omega)
  have h1 := Nat.choose_succ_right_eq (2 * m) m
  have h2 := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  have h1' : ((2 * m).choose (m + 1) : ℤ) * (m + 1) = (2 * m).choose m * m := by
    rw [show 2 * m - m = m by omega] at h1
    exact_mod_cast h1
  have h2' : ((m : ℤ) + 1) * catalan m = (2 * m).choose m := by exact_mod_cast h2
  have : ((m : ℤ) + 1) * line (2 * m) 0 = (m + 1) * catalan m := by
    rw [h, h2']
    linear_combination (-1 : ℤ) * h1'
  exact_mod_cast mul_left_cancel₀ (by positivity : (m : ℤ) + 1 ≠ 0) this

section Path

variable {n : ℕ}

theorem IsPath.unique (h : Γ.IsPath n) {v w : Γ.V} (hv : Γ.depth v ≤ n)
    (hvw : Γ.depth v = Γ.depth w) : v = w :=
  (h.1 _ hv).unique rfl hvw.symm

theorem IsPath.mono {m : ℕ} (h : Γ.IsPath n) (hm : m ≤ n) : Γ.IsPath m :=
  ⟨fun j hj => h.1 j (hj.trans hm), fun v w hvw hw => h.2 v w hvw (hw.trans hm)⟩

theorem isPath_zero : Γ.IsPath 0 := by
  refine ⟨fun j hj => ⟨Γ.root, by show Γ.depth Γ.root = j; rw [depth_root]; omega, fun v hv => ?_⟩,
    fun v w hvw hw => ?_⟩
  · exact (Γ.depth_eq_zero v).1 (by omega)
  · omega

theorem parents_eq (h : Γ.IsPath n) {w p : Γ.V} (hw : Γ.depth w ≤ n + 1) (hp : p ∈ Γ.nbr w)
    (hpw : Γ.depth p + 1 = Γ.depth w) :
    (Γ.nbr w).filter (fun t => Γ.depth t + 1 = Γ.depth w) = {p} := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨_, ht⟩ => h.unique (by omega) (by omega), fun ht => ht ▸ ⟨hp, hpw⟩⟩

theorem exists_parent' {w : Γ.V} (hw : Γ.depth w ≠ 0) :
    ∃ p ∈ Γ.nbr w, Γ.depth p + 1 = Γ.depth w := by
  obtain ⟨p, hp, hd⟩ := Γ.exists_parent w fun h => hw (by rw [h, depth_root])
  exact ⟨p, mem_nbr.2 (by rwa [Γ.edges_symm]), hd.symm⟩

theorem children_eq (h : Γ.IsPath n) {w : Γ.V} (hw : Γ.depth w + 1 ≤ n) :
    ∃ c, (Γ.nbr w).filter (fun t => Γ.depth t = Γ.depth w + 1) = {c} ∧ Γ.edges c w = 1 ∧
      Γ.depth c = Γ.depth w + 1 := by
  obtain ⟨c, hc, -⟩ := h.1 (Γ.depth w + 1) hw
  have hcw : Γ.edges w c = 1 := h.2 w c hc (by omega)
  refine ⟨c, ?_, by rwa [Γ.edges_symm], hc⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨_, ht⟩ => h.unique (by omega) (by omega), fun ht => ht ▸ ⟨mem_nbr.2 (by omega), hc⟩⟩

theorem walks_step (h : Γ.IsPath n) {r : ℕ} (hr : r ≤ n)
    (ih : ∀ t, Γ.depth t ≤ n → Γ.walks r Γ.root t = line r (Γ.depth t)) {w : Γ.V}
    (hw : Γ.depth w ≤ n) : Γ.walks (r + 1) Γ.root w = line (r + 1) (Γ.depth w) := by
  rw [walks_succ_last, sum_nbr_split]
  have hchild : ∑ t ∈ (Γ.nbr w).filter (fun t => Γ.depth t = Γ.depth w + 1),
      Γ.walks r Γ.root t * Γ.edges t w = line r (Γ.depth w + 1) := by
    rcases Nat.lt_or_ge (Γ.depth w) n with hlt | hge
    · obtain ⟨c, hc, hcw, hdc⟩ := children_eq h (show Γ.depth w + 1 ≤ n by omega)
      rw [hc, Finset.sum_singleton, hcw, mul_one, ih c (by omega), hdc]
    · rw [line_eq_zero (by omega)]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [walks_eq_zero_of_depth (by have := (Finset.mem_filter.1 ht).2; omega), zero_mul]
  rw [hchild]
  rcases Nat.eq_zero_or_pos (Γ.depth w) with h0 | hpos
  · rw [Finset.filter_false_of_mem (fun t _ => by omega), Finset.sum_empty, h0, line]
    simp
  · obtain ⟨p, hp, hpw⟩ := exists_parent' (show Γ.depth w ≠ 0 by omega)
    rw [parents_eq h (by omega) hp hpw, Finset.sum_singleton, h.2 p w hpw.symm hw, mul_one,
      ih p (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, Γ.depth w = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hj, line, show Γ.depth p = j by omega]

theorem walks_path (h : Γ.IsPath n) : ∀ r ≤ n + 1, ∀ t, Γ.depth t ≤ n →
    Γ.walks r Γ.root t = line r (Γ.depth t) := by
  intro r
  induction r with
  | zero =>
    intro _ t _
    rw [walks_zero, line]
    simp only [eq_comm (a := Γ.root), ← Γ.depth_eq_zero]
  | succ r ih =>
    intro hr t ht
    exact walks_step h (by omega) (ih (by omega)) ht

theorem walks_top (h : Γ.IsPath n) {p w : Γ.V} (hp : Γ.depth p = n) (hw : Γ.depth w = n + 1) :
    Γ.walks (n + 1) Γ.root w = Γ.edges p w := by
  rw [walks_succ_last, sum_nbr_split]
  have hch : ∑ t ∈ (Γ.nbr w).filter (fun t => Γ.depth t = Γ.depth w + 1),
      Γ.walks n Γ.root t * Γ.edges t w = 0 := Finset.sum_eq_zero fun t ht => by
    rw [walks_eq_zero_of_depth (by have := (Finset.mem_filter.1 ht).2; omega), zero_mul]
  rw [hch, add_zero]
  obtain ⟨p', hp', hpw⟩ := exists_parent' (show Γ.depth w ≠ 0 by omega)
  have hpp : p' = p := h.unique (by omega) (by omega)
  rw [hpp] at hp' hpw
  rw [parents_eq h (by omega) hp' hpw, Finset.sum_singleton,
    walks_path h n (by omega) p (by omega), hp, line_self, one_mul]

end Path


end RootedGraph

abbrev halfLine : RootedGraph where
  V := ℕ
  root := 0
  edges i j := if i + 1 = j ∨ j + 1 = i then 1 else 0
  depth := id
  edges_symm v w := by simp only [or_comm]
  locallyFinite v := (Set.finite_Iic (v + 1)).subset fun w hw => by
    simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hw
    simp only [Set.mem_Iic]
    omega
  depth_eq_zero _ := Iff.rfl
  depth_step v w h := by
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
    simp only [id]
    omega
  exists_parent v hv := ⟨v - 1, by
    have : v ≠ 0 := hv
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    omega, by simp only [id]; omega⟩

namespace RootedGraph

open scoped Classical

theorem isPath_halfLine (n : ℕ) : halfLine.IsPath n :=
  ⟨fun j _ => ⟨j, rfl, fun _ hv => hv⟩, fun v w hvw _ => by
    change w = v + 1 at hvw
    simp [halfLine, hvw]⟩

theorem catalan_eq_sum (m : ℕ) : catalan m = ∑ j ∈ Finset.range (m + 1), line m j ^ 2 := by
  rw [← line_catalan]
  have h2m := walks_path (isPath_halfLine (2 * m)) (2 * m) (by omega) (0 : ℕ) (Nat.zero_le _)
  change halfLine.walks (2 * m) 0 0 = line (2 * m) 0 at h2m
  rw [← h2m, walks_two_mul]
  have hm : ∀ t : ℕ, t ≤ m → halfLine.walks m 0 t = line m t := fun t ht =>
    walks_path (isPath_halfLine m) m (by omega) t ht
  have hsub : halfLine.reach m 0 ⊆ Finset.range (m + 1) := fun (t : ℕ) ht => by
    have : t ≤ 0 + m := depth_le_of_mem_reach ht
    exact Finset.mem_range.2 (by omega)
  rw [Finset.sum_subset hsub fun t ht htr => by rw [walks_eq_zero htr]; rfl]
  refine Finset.sum_congr rfl fun (t : ℕ) ht => ?_
  rw [hm t (by have := Finset.mem_range.1 ht; omega)]

variable {Γ : RootedGraph} {n : ℕ}

theorem moment_succ (h : Γ.IsPath n) {p : Γ.V} (hp : Γ.depth p = n) :
    Γ.walks (2 * (n + 1)) Γ.root Γ.root + 1 = catalan (n + 1) +
      ∑ t ∈ (Γ.nbr p).filter (fun t => Γ.depth t = n + 1), Γ.edges p t ^ 2 := by
  rw [walks_two_mul, ← Finset.sum_filter_add_sum_filter_not (Γ.reach (n + 1) Γ.root)
    (fun t => Γ.depth t ≤ n), catalan_eq_sum, Finset.sum_range_succ, line_self]
  have hA : ∑ t ∈ (Γ.reach (n + 1) Γ.root).filter (fun t => Γ.depth t ≤ n),
      Γ.walks (n + 1) Γ.root t ^ 2 = ∑ j ∈ Finset.range (n + 1), line (n + 1) j ^ 2 := by
    refine (Finset.sum_congr rfl fun t ht => by
      rw [walks_path h (n + 1) le_rfl t (Finset.mem_filter.1 ht).2]).trans ?_
    rw [← Finset.sum_image (g := Γ.depth) (f := fun j => line (n + 1) j ^ 2) fun t₁ h₁ t₂ _ h₁₂ =>
      h.unique (Finset.mem_filter.1 h₁).2 h₁₂]
    refine Finset.sum_subset (fun j hj => ?_) fun j hj hjn => ?_
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 ht).2; omega)
    · obtain ⟨v, hv, -⟩ := h.1 j (by have := Finset.mem_range.1 hj; omega)
      have hvr : v ∉ Γ.reach (n + 1) Γ.root := fun hvr => hjn (Finset.mem_image.2
        ⟨v, Finset.mem_filter.2 ⟨hvr, by have := Finset.mem_range.1 hj; omega⟩, hv⟩)
      rw [← hv, ← walks_path h (n + 1) le_rfl v (by have := Finset.mem_range.1 hj; omega),
        walks_eq_zero hvr]
      rfl
  have hB : ∑ t ∈ (Γ.reach (n + 1) Γ.root).filter (fun t => ¬ Γ.depth t ≤ n),
      Γ.walks (n + 1) Γ.root t ^ 2 =
        ∑ t ∈ (Γ.nbr p).filter (fun t => Γ.depth t = n + 1), Γ.edges p t ^ 2 := by
    have hdep : ∀ t ∈ (Γ.reach (n + 1) Γ.root).filter (fun t => ¬ Γ.depth t ≤ n),
        Γ.depth t = n + 1 := fun t ht => by
      have := depth_le_of_mem_reach (Finset.mem_filter.1 ht).1
      have := (Finset.mem_filter.1 ht).2
      rw [depth_root] at *
      omega
    refine (Finset.sum_congr rfl fun t ht => by rw [walks_top h hp (hdep t ht)]).trans ?_
    have h1 := Finset.sum_subset (Finset.subset_union_left
      (s₁ := (Γ.reach (n + 1) Γ.root).filter (fun t => ¬ Γ.depth t ≤ n))
      (s₂ := (Γ.nbr p).filter (fun t => Γ.depth t = n + 1))) (f := fun t => Γ.edges p t ^ 2)
      fun t htU ht => by
        have hz : Γ.edges p t = 0 := by
          by_contra hne
          rcases Finset.mem_union.1 htU with h' | h'
          · exact ht h'
          · have hdt := (Finset.mem_filter.1 h').2
            have hr : t ∈ Γ.reach (n + 1) Γ.root := mem_reach (by rwa [walks_top h hp hdt])
            exact ht (Finset.mem_filter.2 ⟨hr, by omega⟩)
        simp [hz]
    have h2 := Finset.sum_subset (Finset.subset_union_right
      (s₁ := (Γ.reach (n + 1) Γ.root).filter (fun t => ¬ Γ.depth t ≤ n)))
      (f := fun t => Γ.edges p t ^ 2) fun t htU ht => by
        have hz : Γ.edges p t = 0 := by
          by_contra hne
          rcases Finset.mem_union.1 htU with h' | h'
          · exact ht (Finset.mem_filter.2 ⟨mem_nbr.2 hne, hdep t h'⟩)
          · exact ht h'
        simp [hz]
    exact h1.trans h2.symm
  rw [hA, hB]
  ring

theorem sum_children_eq_one (h : Γ.IsPath n) {p : Γ.V} (hp : Γ.depth p = n) :
    Γ.IsPath (n + 1) ↔
      ∑ t ∈ (Γ.nbr p).filter (fun t => Γ.depth t = n + 1), Γ.edges p t ^ 2 = 1 := by
  set C := (Γ.nbr p).filter (fun t => Γ.depth t = n + 1)
  have hC : ∀ w, Γ.depth w = n + 1 → w ∈ C := fun w hw => by
    obtain ⟨q, hq, hqw⟩ := exists_parent' (show Γ.depth w ≠ 0 by omega)
    obtain rfl : q = p := h.unique (by omega) (by omega)
    exact Finset.mem_filter.2 ⟨mem_nbr.2 (by rw [Γ.edges_symm]; exact mem_nbr.1 hq), hw⟩
  have hpos : ∀ t ∈ C, 1 ≤ Γ.edges p t ^ 2 := fun t ht =>
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (mem_nbr.1 (Finset.mem_filter.1 ht).1))
  constructor
  · intro h'
    obtain ⟨c, hc, -⟩ := h'.1 (n + 1) le_rfl
    have hCc : C = {c} := Finset.eq_singleton_iff_unique_mem.2 ⟨hC c hc, fun t ht =>
      h'.unique (by have := (Finset.mem_filter.1 ht).2; omega)
        ((Finset.mem_filter.1 ht).2.trans hc.symm)⟩
    rw [hCc, Finset.sum_singleton, h'.2 p c (by omega) (by omega)]
    norm_num
  · intro hsum
    have hcard : C.card ≤ 1 := by
      have := Finset.card_nsmul_le_sum C _ 1 hpos
      simpa [hsum] using this
    obtain ⟨c, hcC⟩ : C.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.1 hem, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hCc : C = {c} := Finset.eq_singleton_iff_unique_mem.2 ⟨hcC, fun t ht =>
      Finset.card_le_one.1 hcard t ht c hcC⟩
    have hdc : Γ.depth c = n + 1 := (Finset.mem_filter.1 hcC).2
    have hec : Γ.edges p c = 1 := by
      rw [hCc, Finset.sum_singleton] at hsum
      exact (pow_eq_one_iff.1 hsum).resolve_right (by norm_num)
    refine ⟨fun j hj => ?_, fun v w hvw hw => ?_⟩
    · rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
      · exact h.1 j (by omega)
      · obtain rfl : j = n + 1 := by omega
        refine ⟨c, hdc, fun w hw => ?_⟩
        have hwC := hC w hw
        rwa [hCc, Finset.mem_singleton] at hwC
    · rcases Nat.lt_or_ge (Γ.depth w) (n + 1) with hwn | hwn
      · exact h.2 v w hvw (by omega)
      · obtain rfl : v = p := h.unique (by omega) (by omega)
        have hwC := hC w (by omega)
        rw [hCc, Finset.mem_singleton] at hwC
        rwa [hwC]

theorem isPath_succ_iff (h : Γ.IsPath n) :
    Γ.IsPath (n + 1) ↔ Γ.walks (2 * (n + 1)) Γ.root Γ.root = catalan (n + 1) := by
  obtain ⟨p, hp, -⟩ := h.1 n le_rfl
  rw [sum_children_eq_one h hp]
  have := moment_succ h hp
  omega


theorem walks_depth_pos (v : Γ.V) : 0 < Γ.walks (Γ.depth v) Γ.root v := by
  induction h : Γ.depth v generalizing v with
  | zero =>
    obtain rfl := (Γ.depth_eq_zero v).1 h
    simp [walks_zero]
  | succ n ih =>
    obtain ⟨p, hp, hpv⟩ := exists_parent' (show Γ.depth v ≠ 0 by omega)
    rw [walks_succ_last]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
    exact Nat.mul_pos (ih p (by omega))
      (Nat.pos_of_ne_zero (by rw [Γ.edges_symm]; exact mem_nbr.1 hp))

theorem finite_of_depth_lt {d : ℕ} (h : ∀ v, Γ.depth v < d) : Finite Γ.V :=
  Set.finite_univ_iff.1 ((((Finset.range d).biUnion fun r => Γ.reach r Γ.root) : Set Γ.V).toFinite.subset
    fun v _ => Finset.mem_coe.2 (Finset.mem_biUnion.2
      ⟨Γ.depth v, Finset.mem_range.2 (h v), mem_reach (walks_depth_pos v).ne'⟩))

theorem exists_depth [Infinite Γ.V] (d : ℕ) : ∃ v, Γ.depth v = d := by
  by_contra hd
  push Not at hd
  have key : ∀ m v, Γ.depth v ≠ d + m := by
    intro m
    induction m with
    | zero => exact hd
    | succ m ih =>
      intro v hv
      obtain ⟨p, -, hp⟩ := exists_parent' (show Γ.depth v ≠ 0 by omega)
      exact ih p (by omega)
  have : Finite Γ.V := finite_of_depth_lt (d := d) fun v => by
    by_contra h
    exact key (Γ.depth v - d) v (by omega)
  exact _root_.not_finite Γ.V

theorem exists_depth_eq {v : Γ.V} {k : ℕ} (h : k ≤ Γ.depth v) : ∃ w, Γ.depth w = k := by
  induction hd : Γ.depth v - k generalizing v with
  | zero => exact ⟨v, by omega⟩
  | succ t ih =>
    obtain ⟨p, -, hp⟩ := exists_parent' (show Γ.depth v ≠ 0 by omega)
    exact ih (v := p) (by omega) (by omega)

theorem isPath_of_walks {Γ' : RootedGraph} {k : ℕ}
    (h : ∀ j ≤ k, Γ.walks (2 * j) Γ.root Γ.root = Γ'.walks (2 * j) Γ'.root Γ'.root)
    (hp : Γ.IsPath k) : Γ'.IsPath k := by
  induction k with
  | zero => exact isPath_zero
  | succ k ih =>
    have hk := ih (fun j hj => h j (by omega)) (hp.mono (by omega))
    exact (isPath_succ_iff hk).2
      ((h (k + 1) le_rfl).symm.trans ((isPath_succ_iff (hp.mono (by omega))).1 hp))

section Tail

theorem sum_edges_le_two (hst : ∀ m, n ≤ m → Γ.IsStable m) {v : Γ.V} (hv : n + 1 ≤ Γ.depth v) :
    ∑ t ∈ Γ.nbr v, Γ.edges v t ≤ 2 := by
  rw [sum_nbr_split]
  have hpar : ∑ t ∈ (Γ.nbr v).filter (fun t => Γ.depth t + 1 = Γ.depth v), Γ.edges v t ≤ 1 := by
    obtain ⟨p, hp, hpv⟩ := exists_parent' (show Γ.depth v ≠ 0 by omega)
    have hs := hst (Γ.depth p) (by omega) p v rfl hpv.symm (by rw [Γ.edges_symm]; exact mem_nbr.1 hp)
    refine (Finset.sum_le_sum_of_subset fun t ht => ?_).trans
      (by rw [Finset.sum_singleton, Γ.edges_symm, hs.1])
    rw [Finset.mem_filter] at ht
    exact Finset.mem_singleton.2 (hs.2.2 t (by omega) (by rw [Γ.edges_symm]; exact mem_nbr.1 ht.1))
  have hch : ∑ t ∈ (Γ.nbr v).filter (fun t => Γ.depth t = Γ.depth v + 1), Γ.edges v t ≤ 1 := by
    by_cases hne : ((Γ.nbr v).filter (fun t => Γ.depth t = Γ.depth v + 1)).Nonempty
    · obtain ⟨c, hc⟩ := hne
      rw [Finset.mem_filter] at hc
      have hs := hst (Γ.depth v) (by omega) v c rfl hc.2 (mem_nbr.1 hc.1)
      refine (Finset.sum_le_sum_of_subset fun t ht => ?_).trans (by rw [Finset.sum_singleton, hs.1])
      rw [Finset.mem_filter] at ht
      exact Finset.mem_singleton.2 (hs.2.1 t ht.2 (mem_nbr.1 ht.1))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
      exact zero_le_one
  omega

theorem walks_le_two_pow (hst : ∀ m, n ≤ m → Γ.IsStable m) :
    ∀ t (v w : Γ.V), n + 1 + t ≤ Γ.depth v → Γ.walks t v w ≤ 2 ^ t := by
  intro t
  induction t with
  | zero =>
    intro v w _
    rw [walks_zero]
    split_ifs <;> simp
  | succ t ih =>
    intro v w hv
    rw [walks_succ]
    calc ∑ u ∈ Γ.nbr v, Γ.edges v u * Γ.walks t u w ≤ ∑ u ∈ Γ.nbr v, Γ.edges v u * 2 ^ t :=
          Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _
            (ih u w (by rcases depth_of_mem_nbr hu with h | h <;> omega))
      _ = (∑ u ∈ Γ.nbr v, Γ.edges v u) * 2 ^ t := by rw [Finset.sum_mul]
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_right _ (sum_edges_le_two hst (by omega))
      _ = 2 ^ (t + 1) := by rw [pow_succ, mul_comm]

theorem walks_root_le_two_pow (hw : ∀ t, Γ.walks (2 * t) Γ.root Γ.root ≤ 4 ^ t) (t : ℕ) (u : Γ.V) :
    Γ.walks t Γ.root u ≤ 2 ^ t := by
  refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ((walks_sq_le t Γ.root u).trans ((hw t).trans_eq ?_))
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul, mul_comm]

theorem pow_fifty_le (t : ℕ) : 50 ^ t * (50 + t) ≤ 50 * 51 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := Nat.pow_le_pow_left (show 50 ≤ 51 by norm_num) t
    rw [pow_succ, pow_succ]
    nlinarith

theorem false_of_certificate (hw : ∀ t, Γ.walks (2 * t) Γ.root Γ.root ≤ 4 ^ t) (S : Finset Γ.V)
    (f : Γ.V → ℕ) (hf : ∀ u ∉ S, f u = 0)
    (hcert : ∀ u ∈ S, 51 * f u ≤ 25 * ∑ x ∈ Γ.nbr u, Γ.edges u x * f x) {u₀ : Γ.V}
    (hu₀ : f u₀ ≠ 0) : False := by
  have hu₀S : u₀ ∈ S := by
    by_contra h
    exact hu₀ (hf u₀ h)
  set F : ℕ → ℕ := fun t => ∑ u ∈ S, Γ.walks t Γ.root u * f u with hF
  have hrow : ∀ u, ∑ x ∈ Γ.nbr u, Γ.edges u x * f x = ∑ x ∈ S, Γ.edges u x * f x := fun u => by
    rw [Finset.sum_subset (Finset.subset_union_left (s₂ := S)) fun x _ hx => by
        rw [not_not.1 (mt mem_nbr.2 hx), zero_mul],
      ← Finset.sum_subset (Finset.subset_union_right (s₁ := Γ.nbr u)) fun x _ hx => by
        rw [hf x hx, mul_zero]]
  have hcol : ∀ t w, ∑ u ∈ S, Γ.walks t Γ.root u * Γ.edges u w ≤ Γ.walks (t + 1) Γ.root w :=
    fun t w => by
      rw [walks_succ_last]
      calc ∑ u ∈ S, Γ.walks t Γ.root u * Γ.edges u w
          ≤ ∑ u ∈ Γ.nbr w ∪ S, Γ.walks t Γ.root u * Γ.edges u w :=
            Finset.sum_le_sum_of_subset Finset.subset_union_right
        _ = ∑ u ∈ Γ.nbr w, Γ.walks t Γ.root u * Γ.edges u w :=
            (Finset.sum_subset Finset.subset_union_left fun u _ hu => by
              rw [Γ.edges_symm, not_not.1 (mt mem_nbr.2 hu), mul_zero]).symm
  have hstep : ∀ t, 51 * F t ≤ 25 * F (t + 1) := fun t => by
    calc 51 * F t = ∑ u ∈ S, Γ.walks t Γ.root u * (51 * f u) := by
          rw [hF, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ u ∈ S, Γ.walks t Γ.root u * (25 * ∑ x ∈ S, Γ.edges u x * f x) :=
          Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left _ (hrow u ▸ hcert u hu)
      _ = 25 * ∑ w ∈ S, (∑ u ∈ S, Γ.walks t Γ.root u * Γ.edges u w) * f w := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 25 * F (t + 1) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hcol t w))
  have hupper : ∀ t, F t ≤ 2 ^ t * ∑ u ∈ S, f u := fun t => by
    rw [hF, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (walks_root_le_two_pow hw t u)
  have hlow : 1 ≤ F (Γ.depth u₀) :=
    (Nat.mul_pos (walks_depth_pos u₀) (Nat.pos_of_ne_zero hu₀)).trans_le
      (Finset.single_le_sum (f := fun u => Γ.walks (Γ.depth u₀) Γ.root u * f u)
        (fun _ _ => Nat.zero_le _) hu₀S)
  set t₀ := Γ.depth u₀
  have hiter : ∀ t, 51 ^ t * F t₀ ≤ 25 ^ t * F (t₀ + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc 51 ^ (t + 1) * F t₀ = 51 * (51 ^ t * F t₀) := by ring
        _ ≤ 51 * (25 ^ t * F (t₀ + t)) := Nat.mul_le_mul_left _ ih
        _ = 25 ^ t * (51 * F (t₀ + t)) := by ring
        _ ≤ 25 ^ t * (25 * F (t₀ + t + 1)) := Nat.mul_le_mul_left _ (hstep _)
        _ = 25 ^ (t + 1) * F (t₀ + (t + 1)) := by rw [← add_assoc]; ring
  set M := 2 ^ t₀ * ∑ u ∈ S, f u
  have hbound : ∀ t, 51 ^ t ≤ 50 ^ t * M := fun t => by
    calc 51 ^ t ≤ 51 ^ t * F t₀ := Nat.le_mul_of_pos_right _ hlow
      _ ≤ 25 ^ t * F (t₀ + t) := hiter t
      _ ≤ 25 ^ t * (2 ^ (t₀ + t) * ∑ u ∈ S, f u) := Nat.mul_le_mul_left _ (hupper _)
      _ = 50 ^ t * M := by
          rw [pow_add, show (50 : ℕ) = 25 * 2 by norm_num, mul_pow]
          ring
  have h1 := pow_fifty_le (50 * M)
  have h2 := Nat.mul_le_mul_left 50 (hbound (50 * M))
  have hpos : 0 < 50 ^ (50 * M) := by positivity
  have h3 : 50 ^ (50 * M) * (50 + 50 * M) ≤ 50 ^ (50 * M) * (50 * M) := by
    calc _ ≤ 50 * 51 ^ (50 * M) := h1
      _ ≤ 50 * (50 ^ (50 * M) * M) := h2
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_left h3 hpos
  omega

theorem exists_chain (z : Γ.V) : ∃ c : ℕ → Γ.V, ∀ j ≤ Γ.depth z, Γ.depth (c j) = j ∧
    (j = Γ.depth z → c j = z) ∧ (j < Γ.depth z → Γ.edges (c j) (c (j + 1)) ≠ 0) := by
  induction hd : Γ.depth z generalizing z with
  | zero => exact ⟨fun _ => z, fun j hj => ⟨show Γ.depth z = j by omega, fun _ => rfl, fun h => by omega⟩⟩
  | succ m ih =>
    obtain ⟨p, hp, hpz⟩ := exists_parent' (show Γ.depth z ≠ 0 by omega)
    obtain ⟨c, hc⟩ := ih p (by omega)
    refine ⟨fun j => if j = m + 1 then z else c j, fun j hj => ?_⟩
    by_cases hjm : j = m + 1
    · subst hjm
      dsimp only
      exact ⟨by rw [ite_eq_left rfl]; exact hd, fun _ => ite_eq_left rfl, fun h => by omega⟩
    · have hc' := hc j (by omega)
      dsimp only
      rw [ite_eq_right hjm]
      refine ⟨hc'.1, fun h => by omega, fun _ => ?_⟩
      by_cases hj1 : j + 1 = m + 1
      · rw [ite_eq_left hj1, hc'.2.1 (by omega), Γ.edges_symm]
        exact mem_nbr.1 hp
      · rw [ite_eq_right hj1]
        exact hc'.2.2 (by omega)

def tailWeight (k : ℕ) : ℕ := [0, 20, 41, 64, 90, 121, 157, 201, 157, 121, 90, 64, 41, 20, 0].getD k 0

theorem tailWeight_pair : ∀ k < 14, 1 ≤ k → k ≠ 7 →
    51 * tailWeight k ≤ 25 * (tailWeight (k - 1) + tailWeight (k + 1)) := by decide

theorem le_sum_nbr (f : Γ.V → ℕ) {u : Γ.V} {T : Finset Γ.V} (hT : T ⊆ Γ.nbr u) :
    ∑ x ∈ T, Γ.edges u x * f x ≤ ∑ x ∈ Γ.nbr u, Γ.edges u x * f x :=
  Finset.sum_le_sum_of_subset hT

theorem false_of_spine (hw : ∀ t, Γ.walks (2 * t) Γ.root Γ.root ≤ 4 ^ t) {D : ℕ} (hD : 6 ≤ D)
    (c : ℕ → Γ.V) (hc : ∀ j ≤ D + 6, Γ.depth (c j) = j)
    (hadj : ∀ j < D + 6, Γ.edges (c j) (c (j + 1)) ≠ 0) (W : Finset Γ.V)
    (hW : ∀ w ∈ W, Γ.depth w = D + 1 ∧ w ≠ c (D + 1) ∧ Γ.edges (c D) w ≠ 0)
    (hjunction : W.Nonempty ∨ 2 ≤ Γ.edges (c D) (c (D + 1))) : False := by
  set f : Γ.V → ℕ := fun u =>
    (if D ≤ Γ.depth u + 6 ∧ Γ.depth u ≤ D + 6 ∧ u = c (Γ.depth u) then
      tailWeight (Γ.depth u + 7 - D) else 0) + if u ∈ W then 98 else 0 with hf
  have hcW : ∀ j ≤ D + 6, c j ∉ W := fun j hj hcj => by
    obtain ⟨h1, h2, -⟩ := hW _ hcj
    rw [hc j hj] at h1
    exact h2 (by rw [h1])
  have hfc : ∀ j, D ≤ j + 6 → j ≤ D + 6 → f (c j) = tailWeight (j + 7 - D) := fun j h1 h2 => by
    simp [hf, hc j h2, hcW j h2, h1, h2]
  have hfw : ∀ w ∈ W, f w = 98 := fun w hw => by
    obtain ⟨h1, h2, -⟩ := hW w hw
    simp only [hf, h1, ite_eq_left hw]
    rw [ite_eq_right fun h => h2 h.2.2, zero_add]
  have hnbr : ∀ j < D + 6, c (j + 1) ∈ Γ.nbr (c j) ∧ c j ∈ Γ.nbr (c (j + 1)) := fun j hj =>
    ⟨mem_nbr.2 (hadj j hj), mem_nbr.2 (by rw [Γ.edges_symm]; exact hadj j hj)⟩
  have hne : ∀ i j, i ≤ D + 6 → j ≤ D + 6 → i ≠ j → c i ≠ c j := fun i j hi hj hij h =>
    hij (by rw [← hc i hi, ← hc j hj, h])
  set S := (Finset.range 13).image (fun i => c (D - 6 + i)) ∪ W
  refine false_of_certificate hw S f (fun u hu => ?_) (fun u hu => ?_)
    (u₀ := c D) (by rw [hfc D (by omega) (by omega), show D + 7 - D = 7 by omega]; decide)
  · have hu' : u ∉ W := fun h => hu (Finset.mem_union_right _ h)
    simp only [hf, ite_eq_right hu', add_zero]
    rw [ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hu (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨Γ.depth u + 6 - D, Finset.mem_range.2 (by omega), by
        rw [show D - 6 + (Γ.depth u + 6 - D) = Γ.depth u by omega]; exact h3.symm⟩))
  · rcases Finset.mem_union.1 hu with hu | hu
    swap
    · obtain ⟨h1, -, h3⟩ := hW u hu
      rw [hfw u hu]
      calc 51 * 98 ≤ 25 * (Γ.edges u (c D) * f (c D)) := by
            rw [hfc D (by omega) (by omega), show D + 7 - D = 7 by omega]
            have : 1 ≤ Γ.edges u (c D) := Nat.pos_of_ne_zero (by rw [Γ.edges_symm]; exact h3)
            have h7 : tailWeight 7 = 201 := by decide
            rw [h7]
            omega
        _ ≤ 25 * ∑ x ∈ Γ.nbr u, Γ.edges u x * f x := by
            refine Nat.mul_le_mul_left _ ?_
            have := le_sum_nbr f (u := u) (T := {c D}) (Finset.singleton_subset_iff.2
              (mem_nbr.2 (by rw [Γ.edges_symm]; exact h3)))
            rwa [Finset.sum_singleton] at this
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range] at hi
    set j := D - 6 + i with hj
    rw [hfc j (by omega) (by omega)]
    have hk : j + 7 - D = i + 1 := by omega
    rw [hk]
    have hone : ∀ x ∈ Γ.nbr (c j), f x ≤ Γ.edges (c j) x * f x := fun x hx =>
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mem_nbr.1 hx))
    by_cases hi6 : i = 6
    · subst hi6
      have hjD : j = D := by omega
      rw [hjD]
      have hlo := (hnbr (D - 1) (by omega)).2
      have hhi := (hnbr D (by omega)).1
      rw [show D - 1 + 1 = D by omega] at hlo
      have hsub : insert (c (D - 1)) (insert (c (D + 1)) W) ⊆ Γ.nbr (c D) := by
        refine Finset.insert_subset hlo (Finset.insert_subset hhi fun w hw => mem_nbr.2 (hW w hw).2.2)
      have h1 : c (D - 1) ∉ insert (c (D + 1)) W := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hne _ _ (by omega) (by omega) (by omega), hcW _ (by omega)⟩
      have h2 : c (D + 1) ∉ W := fun h => (hW _ h).2.1 rfl
      have key := le_sum_nbr f hsub
      rw [Finset.sum_insert h1, Finset.sum_insert h2] at key
      have hW98 : 98 * W.card ≤ ∑ x ∈ W, Γ.edges (c D) x * f x := by
        rw [Finset.card_eq_sum_ones, Finset.mul_sum]
        exact Finset.sum_le_sum fun w hw => by
          rw [hfw w hw, mul_one]
          exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (hW w hw).2.2)
      have e1 : f (c (D - 1)) = 157 := by
        rw [hfc _ (by omega) (by omega), show D - 1 + 7 - D = 6 by omega]; decide
      have e2 : f (c (D + 1)) = 157 := by
        rw [hfc _ (by omega) (by omega), show D + 1 + 7 - D = 8 by omega]; decide
      have e0 : tailWeight (6 + 1) = 201 := by decide
      have ea : 1 ≤ Γ.edges (c D) (c (D - 1)) := Nat.pos_of_ne_zero (mem_nbr.1 hlo)
      have eb : 1 ≤ Γ.edges (c D) (c (D + 1)) := Nat.pos_of_ne_zero (mem_nbr.1 hhi)
      rw [e1, e2] at key
      rw [e0]
      have hj' : 1 ≤ W.card ∨ 2 ≤ Γ.edges (c D) (c (D + 1)) := by
        rcases hjunction with h | h
        · exact Or.inl (Finset.card_pos.2 h)
        · exact Or.inr h
      rcases hj' with h | h <;> nlinarith
    have hpair := tailWeight_pair (i + 1) (by omega) (by omega) (by omega)
    rw [show i + 1 - 1 = i by omega] at hpair
    refine hpair.trans (Nat.mul_le_mul_left _ ?_)
    have hlow : 1 ≤ i → tailWeight i ≤ f (c (j - 1)) ∧ c (j - 1) ∈ Γ.nbr (c j) := fun h1 => by
      have := (hnbr (j - 1) (by omega)).2
      rw [show j - 1 + 1 = j by omega] at this
      exact ⟨by rw [hfc _ (by omega) (by omega), show j - 1 + 7 - D = i by omega], this⟩
    have hhigh : i ≤ 11 → tailWeight (i + 2) ≤ f (c (j + 1)) ∧ c (j + 1) ∈ Γ.nbr (c j) := fun h1 =>
      ⟨by rw [hfc _ (by omega) (by omega), show j + 1 + 7 - D = i + 2 by omega],
        (hnbr j (by omega)).1⟩
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨a, ha⟩ := hhigh (by omega)
      have := le_sum_nbr f (Finset.singleton_subset_iff.2 ha)
      rw [Finset.sum_singleton] at this
      have h0w : tailWeight 0 = 0 := rfl
      rw [h0w, zero_add]
      exact a.trans ((hone _ ha).trans this)
    by_cases h12 : i = 12
    · subst h12
      obtain ⟨a, ha⟩ := hlow (by omega)
      have := le_sum_nbr f (Finset.singleton_subset_iff.2 ha)
      rw [Finset.sum_singleton] at this
      have h14 : tailWeight (12 + 1 + 1) = 0 := rfl
      rw [h14, add_zero]
      exact a.trans ((hone _ ha).trans this)
    obtain ⟨a, ha⟩ := hlow (by omega)
    obtain ⟨b, hb⟩ := hhigh (by omega)
    have hab : c (j - 1) ∉ ({c (j + 1)} : Finset Γ.V) :=
      Finset.notMem_singleton.2 (hne _ _ (by omega) (by omega) (by omega))
    have hsum := le_sum_nbr f (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
    rw [Finset.sum_insert hab, Finset.sum_singleton] at hsum
    have hadd := Nat.add_le_add (hone _ ha) (hone _ hb)
    show tailWeight i + tailWeight (i + 2) ≤ _
    omega

theorem isPath_of_walks_le [Infinite Γ.V] (h6 : Γ.IsPath 6)
    (hw : ∀ t, Γ.walks (2 * t) Γ.root Γ.root ≤ 4 ^ t) : ∀ d, Γ.IsPath d := by
  intro d
  induction d with
  | zero => exact isPath_zero
  | succ D ih =>
    by_contra hnot
    have hD : 6 ≤ D := by
      by_contra h
      exact hnot (h6.mono (by omega))
    obtain ⟨z, hz⟩ := exists_depth (Γ := Γ) (D + 6)
    obtain ⟨c, hc⟩ := exists_chain z
    have hcd : ∀ j ≤ D + 6, Γ.depth (c j) = j := fun j hj => (hc j (by omega)).1
    have hadj : ∀ j < D + 6, Γ.edges (c j) (c (j + 1)) ≠ 0 := fun j hj => (hc j (by omega)).2.2 (by omega)
    by_cases hW : ∃ w, Γ.depth w = D + 1 ∧ w ≠ c (D + 1)
    · obtain ⟨w, hw1, hw2⟩ := hW
      obtain ⟨p, hp, hpw⟩ := exists_parent' (show Γ.depth w ≠ 0 by omega)
      have hpD : p = c D := ih.unique (by omega) (by rw [hcd D (by omega)]; omega)
      refine false_of_spine hw hD c hcd hadj {w} (fun x hx => ?_) (Or.inl ⟨w, Finset.mem_singleton_self w⟩)
      rw [Finset.mem_singleton.1 hx]
      exact ⟨hw1, hw2, by rw [← hpD, Γ.edges_symm]; exact mem_nbr.1 hp⟩
    · push Not at hW
      refine false_of_spine hw hD c hcd hadj ∅ (fun x hx => absurd hx (Finset.notMem_empty x))
        (Or.inr ?_)
      have h0 := hadj D (by omega)
      have h1 : Γ.edges (c D) (c (D + 1)) ≠ 1 := by
        intro h1
        refine hnot ⟨fun j hj => ?_, fun v w hvw hw' => ?_⟩
        · rcases Nat.lt_or_ge j (D + 1) with hj' | hj'
          · exact ih.1 j (by omega)
          · obtain rfl : j = D + 1 := by omega
            exact ⟨c (D + 1), hcd _ (by omega), fun y hy => hW y hy⟩
        · rcases Nat.lt_or_ge (Γ.depth w) (D + 1) with hw'' | hw''
          · exact ih.2 v w hvw (by omega)
          · rw [hW w (by omega), ih.unique (v := v) (by omega) (show Γ.depth v = Γ.depth (c D) by
              rw [hcd D (by omega)]; omega)]
            exact h1
      omega

end Tail

end RootedGraph

end MaxQSub.General
