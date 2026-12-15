import MaxQSub.General.Cited
import Mathlib.Data.Finset.Powerset

namespace MaxQSub.General

namespace Ratio

def aTable : List ℕ := [10000, 17692, 16249, 25125, 15461, 23289, 22035, 38145, 15062, 22396, 20254,
  35806, 19194, 32190, 46000, 46000, 14868, 21969, 19488, 33813, 17866, 29213, 45124, 46000, 17160,
  27371, 33309, 46000, 43572, 43572, 46000, 46000]

def bTable : List ℕ := [14609, 21504, 18778, 31732, 16898, 26710, 32239, 46000, 15806, 24081, 23846,
  40315, 33427, 35789, 46000, 46000, 15234, 22779, 20986, 36794, 20763, 32986, 46000, 46000, 31222,
  31222, 45049, 46000, 46000, 46000, 46000, 46000]

def cTable : List ℕ := [10000, 17692, 16249, 25125, 15461, 23289, 22035, 38145, 15062, 22396, 20254,
  35806, 19194, 32190, 35443, 43543, 14868, 21969, 19488, 33813, 17866, 29213, 34115, 42777, 17160,
  27371, 33309, 41884, 32621, 40262, 38120, 46000]

def look (L : List ℕ) (M : Finset ℕ) : ℕ := L.getD (∑ j ∈ M, 2 ^ j) 0

def shift (M : Finset ℕ) : Finset ℕ := (M.filter (· ≠ 0)).image (· - 1)

theorem mem_shift {M : Finset ℕ} {j : ℕ} : j ∈ shift M ↔ j + 1 ∈ M := by
  simp only [shift, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨i, ⟨hi, hi0⟩, hij⟩ => by rwa [← hij, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)],
    fun h => ⟨j + 1, ⟨h, by omega⟩, rfl⟩⟩

def OkNat (q s : ℕ) : Prop := 46000 ≤ s ∨ q * (46000 - s) ≤ 460000000

instance (q s : ℕ) : Decidable (OkNat q s) := by unfold OkNat; infer_instance

theorem certificate : ∀ M ∈ (Finset.range 5).powerset, M ≠ ∅ →
    (0 ∈ M → ∀ J ∈ (shift M).powerset,
      OkNat (look aTable M) (look aTable J + look cTable (shift M \ J))) ∧
    (0 ∉ M → OkNat (look aTable M) (look cTable (shift M))) ∧
    (∀ J ∈ (shift M).powerset, OkNat (look bTable M) (look bTable J + look cTable (shift M \ J))) ∧
    (0 ∉ M → OkNat (look bTable M) (look bTable (shift M))) := by
  decide +kernel

theorem forest_certificate : ∀ K ∈ (Finset.range 4).powerset, (K ≠ ∅ → look cTable K ≤ look aTable K) ∧
    ∀ J ∈ K.powerset, J ≠ ∅ → J ≠ K → look cTable K ≤ look aTable J + look cTable (K \ J) := by
  decide +kernel

theorem pattern_certificate : ∀ M ∈ (Finset.range 5).powerset, 0 ∈ M → (1 ∈ M ∨ 2 ∈ M) →
    (2 ∈ M ∨ 3 ∈ M) → (3 ∈ M ∨ 4 ∈ M) → 31487 < look bTable M := by
  decide +kernel

noncomputable def table (L : List ℕ) (M : Finset ℕ) : ℝ := look L M / 10000

def Ok (q s : ℝ) : Prop := 23 / 5 ≤ s ∨ q * (23 / 5 - s) ≤ 23 / 5

theorem ok_of_okNat {q s : ℕ} (h : OkNat q s) : Ok (q / 10000) (s / 10000) := by
  rcases h with h | h
  · left
    have : (46000 : ℝ) ≤ s := by exact_mod_cast h
    linarith
  · right
    rcases le_or_gt 46000 s with hs | hs
    · have : (46000 : ℝ) ≤ s := by exact_mod_cast hs
      have : (0 : ℝ) ≤ q := by positivity
      nlinarith
    · have : ((q * (46000 - s) : ℕ) : ℝ) ≤ 460000000 := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub hs.le] at this
      push_cast at this
      nlinarith

theorem Ok.mono {q s s' : ℝ} (hq : 0 ≤ q) (h : Ok q s) (hs : s ≤ s') : Ok q s' := by
  rcases h with h | h
  · exact Or.inl (h.trans hs)
  · exact Or.inr (by nlinarith)

noncomputable def iter : ℕ → ℝ
  | 0 => 0
  | n + 1 => 23 / 5 / (23 / 5 - iter n)

theorem iter_le (n : ℕ) : iter n ≤ 3 / 2 := by
  induction n with
  | zero => norm_num [iter]
  | succ n ih =>
    rw [iter, div_le_iff₀ (by linarith)]
    linarith

theorem iter_nonneg (n : ℕ) : 0 ≤ iter n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact div_nonneg (by norm_num) (by linarith [iter_le n])

theorem iter_mono (n : ℕ) : iter n ≤ iter (n + 1) := by
  induction n with
  | zero => exact iter_nonneg 1
  | succ n ih =>
    rw [iter, iter]
    have := iter_le n
    have := iter_le (n + 1)
    gcongr
    linarith

theorem iter_monotone : Monotone iter := monotone_nat_of_le_succ iter_mono

theorem iter_five : 14513 / 10000 ≤ iter 5 := by
  norm_num [iter]

theorem iter_six : 14609 / 10000 ≤ iter 6 := by
  norm_num [iter]

theorem ok_iter (n : ℕ) : Ok (iter (n + 1)) (iter n) := by
  right
  rw [iter, div_mul_cancel₀ _ (by linarith [iter_le n])]

end Ratio

open Ratio in
structure RatioTree (V : Type*) where
  root : V
  parent : V → V
  ratio : V → ℝ
  children : V → Finset V
  mult : V → V → ℕ
  weight : V → V → ℝ
  parent_root : parent root = root
  ratio_pos : ∀ v, v ≠ root → 0 < ratio v
  ineq : ∀ v, v ≠ root → 23 / 5 / ratio v + ∑ c ∈ children v, mult v c * weight v c ≤ 23 / 5
  weight_tree : ∀ v c, c ∈ children v → parent c = v → weight v c = ratio c
  weight_nontree : ∀ v c, c ∈ children v → parent c ≠ v → 2 ≤ weight v c
  mult_pos : ∀ v c, c ∈ children v → 1 ≤ mult v c
  mem_children : ∀ v c, v ≠ root → parent c = v → c ∈ children v

namespace RatioTree

open Ratio

variable {V : Type*} (T : RatioTree V)

def sum (v : V) : ℝ := ∑ c ∈ T.children v, T.mult v c * T.weight v c

open scoped Classical in
def IsSplit (v : V) : Prop :=
  2 ≤ ∑ c ∈ T.children v, T.mult v c * (if T.parent c = v then 1 else 2)

def Holds (v : V) (j : ℕ) : Prop := ∃ w, T.parent^[j] w = v ∧ T.IsSplit w

def Wit (M : Finset ℕ) (v : V) : Prop := ∀ j ∈ M, T.Holds v j

def Deep (n : ℕ) (v : V) : Prop := ∃ w, T.parent^[n] w = v

variable {T}

theorem ne_root {v c : V} (hc : T.parent c = v) (hv : v ≠ T.root) : c ≠ T.root := by
  rintro rfl
  exact hv (hc.symm.trans T.parent_root)

theorem weight_nonneg {v c : V} (hv : v ≠ T.root) (hc : c ∈ T.children v) : 0 ≤ T.weight v c := by
  by_cases hp : T.parent c = v
  · rw [T.weight_tree v c hc hp]
    exact (T.ratio_pos c (ne_root hp hv)).le
  · linarith [T.weight_nontree v c hc hp]

theorem term_nonneg {v c : V} (hv : v ≠ T.root) (hc : c ∈ T.children v) :
    0 ≤ T.mult v c * T.weight v c :=
  mul_nonneg (Nat.cast_nonneg _) (weight_nonneg hv hc)

theorem sum_le {v : V} (hv : v ≠ T.root) {O : Finset V} (hO : O ⊆ T.children v) :
    ∑ c ∈ O, T.mult v c * T.weight v c ≤ T.sum v :=
  Finset.sum_le_sum_of_subset_of_nonneg hO fun _ hc _ => term_nonneg hv hc

theorem le_ratio {v : V} (hv : v ≠ T.root) {q s : ℝ} (hs : s ≤ T.sum v) (hq : Ok q s) :
    q ≤ T.ratio v := by
  have hpos := T.ratio_pos v hv
  have hineq := T.ineq v hv
  have hdiv : 0 < 23 / 5 / T.ratio v := by positivity
  rcases hq with hq | hq
  · exact absurd hineq (by unfold sum at hs; linarith)
  · have hle : 23 / 5 / T.ratio v ≤ 23 / 5 - s := by unfold sum at hs; linarith
    have hgap : 0 < 23 / 5 - s := hdiv.trans_le hle
    rw [div_le_iff₀ hpos] at hle
    nlinarith

theorem one_le_ratio {v : V} (hv : v ≠ T.root) : 1 ≤ T.ratio v :=
  le_ratio hv (Finset.sum_nonneg fun _ hc => term_nonneg hv hc) (Or.inr (by norm_num))

theorem one_le_weight {v c : V} (hv : v ≠ T.root) (hc : c ∈ T.children v) : 1 ≤ T.weight v c := by
  by_cases hp : T.parent c = v
  · rw [T.weight_tree v c hc hp]
    exact one_le_ratio (ne_root hp hv)
  · linarith [T.weight_nontree v c hc hp]

theorem weight_le_term {v c : V} (hv : v ≠ T.root) (hc : c ∈ T.children v) :
    T.weight v c ≤ T.mult v c * T.weight v c := by
  have : (1 : ℝ) ≤ T.mult v c := by exact_mod_cast T.mult_pos v c hc
  nlinarith [weight_nonneg hv hc]

theorem child_of_iterate {v w : V} {j : ℕ} (hw : T.parent^[j + 1] w = v) (hv : v ≠ T.root) :
    T.parent^[j] w ∈ T.children v ∧ T.parent (T.parent^[j] w) = v := by
  rw [Function.iterate_succ_apply'] at hw
  exact ⟨T.mem_children v _ hv hw, hw⟩

theorem Deep.mono {n m : ℕ} {v : V} (hmn : m ≤ n) (h : T.Deep n v) : T.Deep m v := by
  obtain ⟨w, hw⟩ := h
  refine ⟨T.parent^[n - m] w, ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn, hw]

theorem iter_le_ratio {n : ℕ} {v : V} (hv : v ≠ T.root) (h : T.Deep n v) : iter (n + 1) ≤ T.ratio v := by
  induction n generalizing v with
  | zero => simpa [iter] using one_le_ratio hv
  | succ n ih =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨hc, hp⟩ := child_of_iterate hw hv
    have hc' := ih (ne_root hp hv) ⟨w, rfl⟩
    refine le_ratio hv ?_ (ok_iter (n + 1))
    calc iter (n + 1) ≤ T.weight v _ := by rwa [T.weight_tree v _ hc hp]
      _ ≤ T.mult v _ * T.weight v _ := weight_le_term hv hc
      _ ≤ T.sum v := by
        simpa using sum_le hv (Finset.singleton_subset_iff.2 hc)

end RatioTree


section Tables

open Ratio

theorem table_a_empty : table aTable ∅ = 1 := by norm_num [table, look, aTable]

theorem table_b_empty : table bTable ∅ = 14609 / 10000 := by norm_num [table, look, bTable]

theorem table_c_empty : table cTable ∅ = 1 := by norm_num [table, look, cTable]

theorem ok_table {L₁ L₂ : List ℕ} {M J : Finset ℕ} (h : OkNat (look L₁ M) (look L₂ J)) :
    Ok (table L₁ M) (table L₂ J) :=
  ok_of_okNat h

theorem ok_table_add {L₁ L₂ L₃ : List ℕ} {M J K : Finset ℕ}
    (h : OkNat (look L₁ M) (look L₂ J + look L₃ K)) :
    Ok (table L₁ M) (table L₂ J + table L₃ K) := by
  have := ok_of_okNat h
  rwa [Nat.cast_add, add_div] at this

theorem table_c_le_a {K : Finset ℕ} (hK : K ⊆ Finset.range 4) (h0 : K ≠ ∅) :
    table cTable K ≤ table aTable K := by
  have := (forest_certificate K (Finset.mem_powerset.2 hK)).1 h0
  unfold table
  gcongr

theorem table_c_le_add {K J : Finset ℕ} (hK : K ⊆ Finset.range 4) (hJ : J ⊆ K) (h0 : J ≠ ∅)
    (hJK : J ≠ K) : table cTable K ≤ table aTable J + table cTable (K \ J) := by
  have := (forest_certificate K (Finset.mem_powerset.2 hK)).2 J (Finset.mem_powerset.2 hJ) h0 hJK
  unfold table
  rw [← add_div]
  gcongr
  exact_mod_cast this

end Tables

namespace RatioTree

open Ratio

variable {V : Type*} {T : RatioTree V}

def HoldsVia (T : RatioTree V) (v c : V) (j : ℕ) : Prop := T.parent c = v ∧ T.Holds c j

theorem exists_holdsVia {M : Finset ℕ} {v : V} (hv : v ≠ T.root) (hM : T.Wit M v) {j : ℕ}
    (hj : j ∈ shift M) : ∃ c ∈ T.children v, T.HoldsVia v c j := by
  obtain ⟨w, hw, hs⟩ := hM (j + 1) (mem_shift.1 hj)
  obtain ⟨hc, hp⟩ := child_of_iterate hw hv
  exact ⟨_, hc, hp, w, rfl, hs⟩

theorem shift_subset {M : Finset ℕ} {h : ℕ} (hM : M ⊆ Finset.range (h + 1)) :
    shift M ⊆ Finset.range h := fun j hj => by
  have := Finset.mem_range.1 (hM (mem_shift.1 hj))
  exact Finset.mem_range.2 (by omega)

theorem table_a_le_term {h : ℕ}
    (ha : ∀ M ⊆ Finset.range h, ∀ u, u ≠ T.root → T.Wit M u → table aTable M ≤ T.ratio u)
    {v c : V} (hv : v ≠ T.root) (hc : c ∈ T.children v) {K : Finset ℕ} (hK : K ⊆ Finset.range h)
    (hhold : ∀ j ∈ K, T.HoldsVia v c j) : table aTable K ≤ T.mult v c * T.weight v c := by
  refine le_trans ?_ (weight_le_term hv hc)
  rcases K.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · rw [table_a_empty]
    exact one_le_weight hv hc
  · have hp := (hhold j hj).1
    rw [T.weight_tree v c hc hp]
    exact ha K hK c (ne_root hp hv) fun i hi => (hhold i hi).2

theorem forest {h : ℕ} (hh : h ≤ 4)
    (ha : ∀ M ⊆ Finset.range h, ∀ u, u ≠ T.root → T.Wit M u → table aTable M ≤ T.ratio u)
    {v : V} (hv : v ≠ T.root) (K : Finset ℕ) : ∀ O : Finset V, K ⊆ Finset.range h →
      O ⊆ T.children v → O.Nonempty → (∀ j ∈ K, ∃ c ∈ O, T.HoldsVia v c j) →
      table cTable K ≤ ∑ c ∈ O, T.mult v c * T.weight v c := by
  classical
  induction K using Finset.strongInduction with
  | H K ih =>
    intro O hK hO hne hcov
    have hK4 : K ⊆ Finset.range 4 := hK.trans (Finset.range_subset_range.2 hh)
    rcases K.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
    · obtain ⟨c, hc⟩ := hne
      rw [table_c_empty]
      calc (1 : ℝ) ≤ T.mult v c * T.weight v c :=
            (one_le_weight hv (hO hc)).trans (weight_le_term hv (hO hc))
        _ ≤ _ := Finset.single_le_sum (fun c' hc' => term_nonneg hv (hO hc')) hc
    obtain ⟨c₁, hc₁, hhold₁⟩ := hcov j₀ hj₀
    set J := K.filter (T.HoldsVia v c₁)
    have hJK : J ⊆ K := Finset.filter_subset _ _
    have hJne : J.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨hj₀, hhold₁⟩⟩
    have haJ := table_a_le_term ha hv (hO hc₁) (hJK.trans hK)
      fun j hj => (Finset.mem_filter.1 hj).2
    have hsplit := (Finset.add_sum_erase O (fun c => T.mult v c * T.weight v c) hc₁).symm
    by_cases hJK' : J = K
    · calc table cTable K ≤ table aTable K := table_c_le_a hK4 (Finset.ne_empty_iff_nonempty.2 ⟨j₀, hj₀⟩)
        _ = table aTable J := by rw [hJK']
        _ ≤ T.mult v c₁ * T.weight v c₁ := haJ
        _ ≤ _ := Finset.single_le_sum (fun c' hc' => term_nonneg hv (hO hc')) hc₁
    have hcov' : ∀ j ∈ K \ J, ∃ c ∈ O.erase c₁, T.HoldsVia v c j := fun j hj => by
      obtain ⟨hjK, hjJ⟩ := Finset.mem_sdiff.1 hj
      obtain ⟨c, hc, hhold⟩ := hcov j hjK
      refine ⟨c, Finset.mem_erase.2 ⟨fun hcc => hjJ ?_, hc⟩, hhold⟩
      exact Finset.mem_filter.2 ⟨hjK, hcc ▸ hhold⟩
    obtain ⟨j₁, hj₁⟩ : (K \ J).Nonempty := by
      by_contra hem
      exact hJK' (Finset.Subset.antisymm hJK (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 hem)))
    obtain ⟨c₂, hc₂, -⟩ := hcov' j₁ hj₁
    have hrest := ih (K \ J) (Finset.sdiff_ssubset hJK hJne) (O.erase c₁)
      (Finset.sdiff_subset.trans hK) ((Finset.erase_subset _ _).trans hO) ⟨c₂, hc₂⟩ hcov'
    calc table cTable K ≤ table aTable J + table cTable (K \ J) :=
          table_c_le_add hK4 hJK (Finset.ne_empty_iff_nonempty.2 hJne) hJK'
      _ ≤ _ := by rw [hsplit]; exact add_le_add haJ hrest

theorem isSplit_of_wit {M : Finset ℕ} {v : V} (hM : T.Wit M v) (h0 : 0 ∈ M) : T.IsSplit v := by
  obtain ⟨w, rfl, hs⟩ := hM 0 h0
  exact hs

variable [DecidableEq V]

theorem sum_eq_add {v c : V} (hc : c ∈ T.children v) :
    T.sum v = T.mult v c * T.weight v c +
      ∑ c' ∈ (T.children v).erase c, T.mult v c' * T.weight v c' :=
  (Finset.add_sum_erase _ _ hc).symm

theorem eq_singleton_of_erase {v c : V} (hc : c ∈ T.children v)
    (hO : ¬ ((T.children v).erase c).Nonempty) : T.children v = {c} := by
  rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hO
  exact hO.resolve_left (Finset.ne_empty_of_mem hc)

omit [DecidableEq V] in
theorem two_le_mult {v c : V} (hsplit : T.IsSplit v) (hC : T.children v = {c}) (hp : T.parent c = v) :
    2 ≤ T.mult v c := by
  unfold IsSplit at hsplit
  simpa only [hC, Finset.sum_singleton, hp, ↓reduceIte, mul_one] using hsplit

omit [DecidableEq V] in
theorem holdsVia_of_singleton {v c : V} {M : Finset ℕ} (hv : v ≠ T.root) (hM : T.Wit M v)
    (hC : T.children v = {c}) : ∀ j ∈ shift M, T.HoldsVia v c j := fun j hj => by
  obtain ⟨c', hc', hhold⟩ := exists_holdsVia hv hM hj
  rw [hC, Finset.mem_singleton] at hc'
  rwa [← hc']

theorem sound_a_step {h : ℕ} (hh : h ≤ 4)
    (ha : ∀ M ⊆ Finset.range h, ∀ u, u ≠ T.root → T.Wit M u → table aTable M ≤ T.ratio u)
    {M : Finset ℕ} (hM5 : M ⊆ Finset.range (h + 1)) {v : V} (hv : v ≠ T.root) (hM : T.Wit M v) :
    table aTable M ≤ T.ratio v := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · rw [table_a_empty]
    exact one_le_ratio hv
  have hcert := certificate M (Finset.mem_powerset.2 (hM5.trans (Finset.range_subset_range.2
    (by omega)))) (Finset.ne_empty_iff_nonempty.2 hMne)
  have hsh := shift_subset hM5
  by_cases h0 : 0 ∈ M
  · have hsplit := isSplit_of_wit hM h0
    obtain ⟨c₁, hc₁⟩ : (T.children v).Nonempty := by
      by_contra hem
      unfold IsSplit at hsplit
      rw [Finset.not_nonempty_iff_eq_empty.1 hem, Finset.sum_empty] at hsplit
      omega
    set J := (shift M).filter (T.HoldsVia v c₁)
    have hJ : J ⊆ shift M := Finset.filter_subset _ _
    have hok := ok_table_add (hcert.1 h0 J (Finset.mem_powerset.2 hJ))
    refine le_ratio hv ?_ hok
    have haJ := table_a_le_term ha hv hc₁ (hJ.trans hsh) fun j hj => (Finset.mem_filter.1 hj).2
    by_cases hO : ((T.children v).erase c₁).Nonempty
    · rw [sum_eq_add hc₁]
      refine add_le_add haJ (forest hh ha hv _ _ (Finset.sdiff_subset.trans hsh)
        (Finset.erase_subset _ _) hO fun j hj => ?_)
      obtain ⟨hjM, hjJ⟩ := Finset.mem_sdiff.1 hj
      obtain ⟨c, hc, hhold⟩ := exists_holdsVia hv hM hjM
      exact ⟨c, Finset.mem_erase.2 ⟨fun hcc => hjJ (Finset.mem_filter.2 ⟨hjM, hcc ▸ hhold⟩), hc⟩,
        hhold⟩
    · have hC := eq_singleton_of_erase hc₁ hO
      have hJM : J = shift M := Finset.filter_true_of_mem (holdsVia_of_singleton hv hM hC)
      rw [hJM, Finset.sdiff_self, table_c_empty, sum, hC, Finset.sum_singleton]
      rw [hJM] at haJ
      by_cases hp : T.parent c₁ = v
      · have hm : (2 : ℝ) ≤ T.mult v c₁ := by exact_mod_cast two_le_mult hsplit hC hp
        have hr := one_le_weight hv hc₁
        have : table aTable (shift M) ≤ T.weight v c₁ := by
          rcases (shift M).eq_empty_or_nonempty with he | ⟨j, hj⟩
          · rw [he, table_a_empty]; exact hr
          · rw [T.weight_tree v c₁ hc₁ hp]
            exact ha _ hsh c₁ (ne_root hp hv) fun i hi =>
              ((Finset.mem_filter.1 (hJM ▸ hi : i ∈ J)).2).2
        nlinarith
      · have hJ0 : shift M = ∅ := by
          rw [← hJM]
          exact Finset.filter_false_of_mem fun j _ hhold => hp hhold.1
        rw [hJ0, table_a_empty]
        have := T.weight_nontree v c₁ hc₁ hp
        have := weight_le_term hv hc₁
        linarith
  · obtain ⟨j, hj⟩ := hMne
    have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
    have hjs : j - 1 ∈ shift M := mem_shift.2 (by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)])
    obtain ⟨c, hc, -⟩ := exists_holdsVia hv hM hjs
    refine le_ratio hv ?_ (ok_table (hcert.2.1 h0))
    exact forest hh ha hv _ _ hsh subset_rfl ⟨c, hc⟩ fun j hj => exists_holdsVia hv hM hj

theorem sound_b_step {h : ℕ} (hh : h ≤ 4)
    (ha : ∀ M ⊆ Finset.range h, ∀ u, u ≠ T.root → T.Wit M u → table aTable M ≤ T.ratio u)
    (hb : ∀ M ⊆ Finset.range h, ∀ u, u ≠ T.root → T.Deep (h + 5) u → T.Wit M u →
      table bTable M ≤ T.ratio u)
    {M : Finset ℕ} (hM5 : M ⊆ Finset.range (h + 1)) {v : V} (hv : v ≠ T.root)
    (hdeep : T.Deep (h + 1 + 5) v) (hM : T.Wit M v) : table bTable M ≤ T.ratio v := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · rw [table_b_empty]
    exact iter_six.trans (iter_le_ratio hv (hdeep.mono (by omega)))
  have hcert := certificate M (Finset.mem_powerset.2 (hM5.trans (Finset.range_subset_range.2
    (by omega)))) (Finset.ne_empty_iff_nonempty.2 hMne)
  have hsh := shift_subset hM5
  obtain ⟨w, hw⟩ := hdeep
  rw [show h + 1 + 5 = h + 5 + 1 by omega] at hw
  obtain ⟨hc₁, hp⟩ := child_of_iterate hw hv
  set c₁ := T.parent^[h + 5] w
  set J := (shift M).filter (T.HoldsVia v c₁)
  have hJ : J ⊆ shift M := Finset.filter_subset _ _
  have hbJ : table bTable J ≤ T.ratio c₁ :=
    hb J (hJ.trans hsh) c₁ (ne_root hp hv) ⟨w, rfl⟩ fun j hj => (Finset.mem_filter.1 hj).2.2
  have hw₁ : T.weight v c₁ = T.ratio c₁ := T.weight_tree v c₁ hc₁ hp
  have hterm := weight_le_term hv hc₁
  rw [hw₁] at hterm
  by_cases hO : ((T.children v).erase c₁).Nonempty
  · refine le_ratio hv ?_ (ok_table_add (hcert.2.2.1 J (Finset.mem_powerset.2 hJ)))
    rw [sum_eq_add hc₁, hw₁]
    refine add_le_add (hbJ.trans hterm) (forest hh ha hv _ _ (Finset.sdiff_subset.trans hsh)
      (Finset.erase_subset _ _) hO fun j hj => ?_)
    obtain ⟨hjM, hjJ⟩ := Finset.mem_sdiff.1 hj
    obtain ⟨c, hc, hhold⟩ := exists_holdsVia hv hM hjM
    exact ⟨c, Finset.mem_erase.2 ⟨fun hcc => hjJ (Finset.mem_filter.2 ⟨hjM, hcc ▸ hhold⟩), hc⟩, hhold⟩
  have hC := eq_singleton_of_erase hc₁ hO
  have hJM : J = shift M := Finset.filter_true_of_mem (holdsVia_of_singleton hv hM hC)
  rw [hJM] at hbJ
  have hsum : T.sum v = T.mult v c₁ * T.ratio c₁ := by
    rw [sum, hC, Finset.sum_singleton, hw₁]
  have hr := one_le_ratio (ne_root hp hv)
  by_cases hm : 2 ≤ T.mult v c₁
  · have hok := ok_table_add (hcert.2.2.1 (shift M) (Finset.mem_powerset.2 subset_rfl))
    rw [Finset.sdiff_self] at hok
    refine le_ratio hv ?_ hok
    have : (2 : ℝ) ≤ T.mult v c₁ := by exact_mod_cast hm
    rw [hsum, table_c_empty]
    nlinarith
  · have h0 : 0 ∉ M := fun h0 => hm (two_le_mult (isSplit_of_wit hM h0) hC hp)
    refine le_ratio hv ?_ (ok_table (hcert.2.2.2 h0))
    exact hbJ.trans (hsum ▸ hterm)

theorem sound : ∀ h ≤ 5,
    (∀ M ⊆ Finset.range h, ∀ v, v ≠ T.root → T.Wit M v → table aTable M ≤ T.ratio v) ∧
    (∀ M ⊆ Finset.range h, ∀ v, v ≠ T.root → T.Deep (h + 5) v → T.Wit M v →
      table bTable M ≤ T.ratio v) := by
  intro h
  induction h with
  | zero =>
    intro _
    refine ⟨fun M hM v hv _ => ?_, fun M hM v hv hdeep _ => ?_⟩
    · rw [Finset.range_zero, Finset.subset_empty] at hM
      rw [hM, table_a_empty]
      exact one_le_ratio hv
    · rw [Finset.range_zero, Finset.subset_empty] at hM
      rw [hM, table_b_empty]
      exact iter_six.trans (iter_le_ratio hv hdeep)
  | succ h ih =>
    intro hh
    obtain ⟨ha, hb⟩ := ih (by omega)
    exact ⟨fun M hM v hv hW => sound_a_step (by omega) ha hM hv hW,
      fun M hM v hv hd hW => sound_b_step (by omega) ha hb hM hv hd hW⟩


omit [DecidableEq V] in
theorem iter_le_chain (u : ℕ → V) {D : ℕ} (hu : ∀ j, 1 ≤ j → j ≤ D → u j ≠ T.root)
    (hch : ∀ j, 1 ≤ j → j < D → T.children (u j) = {u (j + 1)} ∧ T.mult (u j) (u (j + 1)) = 1 ∧
      T.parent (u (j + 1)) = u j)
    (h1 : T.ratio (u 1) ≤ 23 / 5) : ∀ j, 1 ≤ j → j ≤ D →
      T.ratio (u j) ≤ 23 / 5 - iter (j - 1) := by
  intro j hj hjD
  induction j, hj using Nat.le_induction with
  | base => simpa [iter] using h1
  | succ j hj ih =>
    obtain ⟨hC, hm, hp⟩ := hch j hj (by omega)
    have hpos := T.ratio_pos _ (hu j hj (by omega))
    have hineq := T.ineq _ (hu j hj (by omega))
    rw [hC, Finset.sum_singleton, hm, Nat.cast_one, one_mul,
      T.weight_tree _ _ (by rw [hC]; exact Finset.mem_singleton_self _) hp] at hineq
    have ih' := ih (by omega)
    have hit := iter_le (j - 1)
    have hgap : 0 < 23 / 5 - iter (j - 1) := by linarith
    have : iter (j + 1 - 1) ≤ 23 / 5 / T.ratio (u j) := by
      rw [show j + 1 - 1 = j - 1 + 1 by omega, iter]
      exact div_le_div_of_nonneg_left (by norm_num) hpos ih'
    linarith

theorem false_of_chain (u : ℕ → V) {D : ℕ} (hD : 6 ≤ D) (hu : ∀ j, 1 ≤ j → j ≤ D → u j ≠ T.root)
    (hch : ∀ j, 1 ≤ j → j < D → T.children (u j) = {u (j + 1)} ∧ T.mult (u j) (u (j + 1)) = 1 ∧
      T.parent (u (j + 1)) = u j)
    (h1 : T.ratio (u 1) ≤ 23 / 5) (hdeep : T.Deep 10 (u D)) (h0 : T.Holds (u D) 0)
    (hpat : ∀ j, 1 ≤ j → j ≤ 3 → T.Holds (u D) j ∨ T.Holds (u D) (j + 1)) : False := by
  classical
  set M := (Finset.range 5).filter (T.Holds (u D))
  have hM : M ⊆ Finset.range 5 := Finset.filter_subset _ _
  have hmem : ∀ j, j < 5 → T.Holds (u D) j → j ∈ M := fun j hj h =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, h⟩
  have hb := (sound 5 le_rfl).2 M hM (u D) (hu D (by omega) le_rfl) hdeep
    fun j hj => (Finset.mem_filter.1 hj).2
  have hpat' := pattern_certificate M (Finset.mem_powerset.2 hM) (hmem 0 (by omega) h0)
    ((hpat 1 le_rfl (by omega)).imp (hmem 1 (by omega)) (hmem 2 (by omega)))
    ((hpat 2 (by omega) (by omega)).imp (hmem 2 (by omega)) (hmem 3 (by omega)))
    ((hpat 3 (by omega) le_rfl).imp (hmem 3 (by omega)) (hmem 4 (by omega)))
  have hbM : (31487 : ℝ) / 10000 < table bTable M := by
    unfold table
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    exact_mod_cast hpat'
  have hr := iter_le_chain u hu hch h1 D (by omega) le_rfl
  have h5 := iter_monotone (show 5 ≤ D - 1 by omega)
  linarith [iter_five]

end RatioTree


namespace RootedGraph

open scoped Classical

variable (Γ : RootedGraph)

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

section Series

variable {x : ℝ} (hm : ∀ r, (Γ.walks (2 * r) Γ.root Γ.root : ℝ) ≤ x ^ r) (hx : x < 23 / 5)

include hm hx

noncomputable def series (Γ : RootedGraph) (r : ℕ) (v : Γ.V) : ℝ :=
  Γ.walks r Γ.root v * (√(23 / 5))⁻¹ ^ r

omit hm hx in
theorem series_nonneg (r : ℕ) (v : Γ.V) : 0 ≤ Γ.series r v := by
  unfold series; positivity

theorem summable_series (v : Γ.V) : Summable fun r => Γ.series r v := by
  have hx0 : 0 ≤ x := by
    have := hm 1
    simp only [pow_one] at this
    exact (Nat.cast_nonneg _).trans this
  have hq : √x * (√(23 / 5))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact Real.sqrt_lt_sqrt hx0 hx
  refine Summable.of_nonneg_of_le (series_nonneg · v) (fun r => ?_)
    (summable_geometric_of_lt_one (by positivity) hq)
  have hw : (Γ.walks r Γ.root v : ℝ) ≤ √x ^ r := by
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx0]
    exact (by exact_mod_cast walks_sq_le r Γ.root v : ((Γ.walks r Γ.root v : ℕ) : ℝ) ^ 2 ≤
      Γ.walks (2 * r) Γ.root Γ.root).trans (hm r)
  rw [series, mul_pow]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

noncomputable def zvec (Γ : RootedGraph) (v : Γ.V) : ℝ := ∑' r, Γ.series r v

theorem zvec_pos (v : Γ.V) : 0 < Γ.zvec v := by
  refine lt_of_lt_of_le ?_ ((summable_series hm hx v).le_tsum (Γ.depth v)
    fun j _ => series_nonneg j v)
  unfold series
  have := walks_depth_pos v
  positivity

theorem adj_zvec_le (v : Γ.V) :
    ∑ w ∈ Γ.nbr v, (Γ.edges v w : ℝ) * Γ.zvec w ≤ √(23 / 5) * Γ.zvec v := by
  have hs := summable_series hm hx
  have hl : ∀ r : ℕ, √(23 / 5) * (√(23 / 5))⁻¹ ^ (r + 1) = (√(23 / 5))⁻¹ ^ r := fun r => by
    have h0 : √(23 / 5) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
  have h1 : ∑ w ∈ Γ.nbr v, (Γ.edges v w : ℝ) * Γ.zvec w =
      ∑' r, ∑ w ∈ Γ.nbr v, (Γ.edges v w : ℝ) * Γ.series r w := by
    rw [Summable.tsum_finsetSum fun w _ => (hs w).mul_left _]
    simp_rw [tsum_mul_left]
    rfl
  have hterm : ∀ r, ∑ w ∈ Γ.nbr v, (Γ.edges v w : ℝ) * Γ.series r w =
      √(23 / 5) * Γ.series (r + 1) v := fun r => by
    rw [series, walks_succ_last]
    push_cast
    rw [mul_left_comm, hl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [series, Γ.edges_symm]
    ring
  rw [h1]
  simp_rw [hterm]
  rw [tsum_mul_left, zvec, (hs v).tsum_eq_zero_add, mul_add]
  have := series_nonneg 0 v
  nlinarith [Real.sqrt_nonneg (23 / 5)]

theorem false_of_finite [Finite Γ.V] (μ : Γ.V → ℝ) (hμ : ∀ v, 0 < μ v)
    (hμA : ∀ v, ∑ᶠ w, (Γ.edges v w : ℝ) * μ w = √6 * μ v) : False := by
  have := Fintype.ofFinite Γ.V
  have hz := zvec_pos hm hx
  have hnbr : ∀ v, ∑ w ∈ Γ.nbr v, (Γ.edges v w : ℝ) * Γ.zvec w =
      ∑ w, (Γ.edges v w : ℝ) * Γ.zvec w := fun v =>
    Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by
      rw [not_not.1 (mt mem_nbr.2 hw)]; simp
  have hμ' : ∀ w, ∑ v, (Γ.edges w v : ℝ) * μ v = √6 * μ w := fun w => by
    rw [← finsum_eq_sum_of_fintype]; exact hμA w
  have hS : 0 < ∑ v, μ v * Γ.zvec v :=
    Finset.sum_pos (fun v _ => mul_pos (hμ v) (hz v)) ⟨Γ.root, Finset.mem_univ _⟩
  have key : √6 * ∑ v, μ v * Γ.zvec v ≤ √(23 / 5) * ∑ v, μ v * Γ.zvec v := by
    calc √6 * ∑ v, μ v * Γ.zvec v = ∑ w, Γ.zvec w * ∑ v, (Γ.edges w v : ℝ) * μ v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by rw [hμ' w]; ring
      _ = ∑ v, μ v * ∑ w, (Γ.edges v w : ℝ) * Γ.zvec w := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
            rw [Γ.edges_symm]; ring
      _ ≤ ∑ v, μ v * (√(23 / 5) * Γ.zvec v) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (hnbr v ▸ adj_zvec_le hm hx v) (hμ v).le
      _ = √(23 / 5) * ∑ v, μ v * Γ.zvec v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
  have h6 := le_of_mul_le_mul_right key hS
  rw [Real.sqrt_le_sqrt_iff (by norm_num)] at h6
  norm_num at h6

end Series

noncomputable def parents (v : Γ.V) : Finset Γ.V :=
  (Γ.nbr v).filter (fun t => Γ.depth t + 1 = Γ.depth v)

noncomputable def children (v : Γ.V) : Finset Γ.V :=
  (Γ.nbr v).filter (fun t => Γ.depth t = Γ.depth v + 1)

theorem depth_ne_zero {v : Γ.V} (hv : v ≠ Γ.root) : Γ.depth v ≠ 0 := fun h =>
  hv ((Γ.depth_eq_zero v).1 h)

theorem parents_nonempty {v : Γ.V} (hv : v ≠ Γ.root) : (Γ.parents v).Nonempty := by
  obtain ⟨p, hp, hpv⟩ := exists_parent' (depth_ne_zero hv)
  exact ⟨p, Finset.mem_filter.2 ⟨hp, hpv⟩⟩

noncomputable def heavy (f : Γ.V → ℝ) (v : Γ.V) : Γ.V :=
  if hv : v = Γ.root then v else ((Γ.parents v).exists_max_image f (parents_nonempty hv)).choose

theorem heavy_root (f : Γ.V → ℝ) : Γ.heavy f Γ.root = Γ.root := by
  simp [heavy]

theorem heavy_spec (f : Γ.V → ℝ) {v : Γ.V} (hv : v ≠ Γ.root) :
    Γ.heavy f v ∈ Γ.parents v ∧ ∀ p ∈ Γ.parents v, f p ≤ f (Γ.heavy f v) := by
  simp only [heavy, hv, ↓reduceDIte]
  exact ((Γ.parents v).exists_max_image f (parents_nonempty hv)).choose_spec

theorem depth_heavy (f : Γ.V → ℝ) {v : Γ.V} (hv : v ≠ Γ.root) :
    Γ.depth (Γ.heavy f v) + 1 = Γ.depth v :=
  (Finset.mem_filter.1 (heavy_spec f hv).1).2

theorem depth_iterate_heavy (f : Γ.V → ℝ) (j : ℕ) {w : Γ.V} (hj : j ≤ Γ.depth w) :
    Γ.depth ((Γ.heavy f)^[j] w) + j = Γ.depth w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have h := ih (by omega)
    have hne : (Γ.heavy f)^[j] w ≠ Γ.root := fun he => by
      rw [he, depth_root] at h; omega
    have := depth_heavy f hne
    omega

theorem mem_parents_of_mem_children {v c : Γ.V} (hc : c ∈ Γ.children v) : v ∈ Γ.parents c := by
  obtain ⟨hn, hd⟩ := Finset.mem_filter.1 hc
  exact Finset.mem_filter.2 ⟨mem_nbr.2 (by rw [Γ.edges_symm]; exact mem_nbr.1 hn), hd.symm⟩

theorem mem_children_of_mem_parents {v c : Γ.V} (hv : v ∈ Γ.parents c) : c ∈ Γ.children v := by
  obtain ⟨hn, hd⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨mem_nbr.2 (by rw [Γ.edges_symm]; exact mem_nbr.1 hn), hd.symm⟩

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

theorem iterate_heavy_eq (f : Γ.V → ℝ) {D j : ℕ} (hP : Γ.IsPath D) {p q : Γ.V}
    (hp : Γ.depth p ≤ D) (hq : Γ.depth q = Γ.depth p + j) : (Γ.heavy f)^[j] q = p := by
  have h := depth_iterate_heavy f j (show j ≤ Γ.depth q by omega)
  exact hP.unique (by omega) (by omega)

section Series

variable {x : ℝ} (hm : ∀ r, (Γ.walks (2 * r) Γ.root Γ.root : ℝ) ≤ x ^ r) (hx : x < 23 / 5)

include hm hx

theorem parent_child_le (v : Γ.V) :
    ∑ p ∈ Γ.parents v, (Γ.edges v p : ℝ) * Γ.zvec p +
      ∑ c ∈ Γ.children v, (Γ.edges v c : ℝ) * Γ.zvec c ≤ √(23 / 5) * Γ.zvec v := by
  rw [parents, children, ← sum_nbr_split (fun w => (Γ.edges v w : ℝ) * Γ.zvec w)]
  exact adj_zvec_le hm hx v

theorem zvec_le_parents {v p : Γ.V} (hp : p ∈ Γ.parents v) :
    Γ.zvec p ≤ ∑ p ∈ Γ.parents v, (Γ.edges v p : ℝ) * Γ.zvec p := by
  have hz := zvec_pos hm hx
  have he : (1 : ℝ) ≤ Γ.edges v p := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hp).1)
  calc Γ.zvec p ≤ (Γ.edges v p : ℝ) * Γ.zvec p := by nlinarith [hz p]
    _ ≤ _ := Finset.single_le_sum (f := fun p => (Γ.edges v p : ℝ) * Γ.zvec p)
        (fun q _ => mul_nonneg (Nat.cast_nonneg _) (hz q).le) hp

omit hm hx in
theorem ratio_ineq {s a b C : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (h : b + C ≤ s * a) :
    s * s / (s * a / b) + s / a * C ≤ s * s := by
  have e : s * s / (s * a / b) = s / a * b := by field_simp
  rw [e, ← mul_add]
  calc s / a * (b + C) ≤ s / a * (s * a) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = s * s := by field_simp

noncomputable def ratioTree : RatioTree Γ.V where
  root := Γ.root
  parent := Γ.heavy Γ.zvec
  ratio v := √(23 / 5) * Γ.zvec v / Γ.zvec (Γ.heavy Γ.zvec v)
  children := Γ.children
  mult := Γ.edges
  weight v c := √(23 / 5) * Γ.zvec c / Γ.zvec v
  parent_root := heavy_root _
  ratio_pos v _ := div_pos (mul_pos (by positivity) (zvec_pos hm hx v)) (zvec_pos hm hx _)
  ineq v hv := by
    have hz := zvec_pos hm hx
    show 23 / 5 / (√(23 / 5) * Γ.zvec v / Γ.zvec (Γ.heavy Γ.zvec v)) +
      ∑ c ∈ Γ.children v, (Γ.edges v c : ℝ) * (√(23 / 5) * Γ.zvec c / Γ.zvec v) ≤ 23 / 5
    have hsum : ∑ c ∈ Γ.children v, (Γ.edges v c : ℝ) * (√(23 / 5) * Γ.zvec c / Γ.zvec v) =
        √(23 / 5) / Γ.zvec v * ∑ c ∈ Γ.children v, (Γ.edges v c : ℝ) * Γ.zvec c := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h := ratio_ineq (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 23 / 5)) (hz v) (hz _)
      ((add_le_add (zvec_le_parents hm hx (heavy_spec Γ.zvec hv).1) le_rfl).trans
        (parent_child_le hm hx v))
    rw [Real.mul_self_sqrt (by norm_num)] at h
    rwa [hsum]
  weight_tree v c _ hp := by rw [hp]
  weight_nontree v c hc hp := by
    have hz := zvec_pos hm hx
    have hvc := mem_parents_of_mem_children hc
    have hcr : c ≠ Γ.root := fun h => by
      have := (Finset.mem_filter.1 hc).2
      rw [h, depth_root] at this
      omega
    obtain ⟨hπ, hmax⟩ := heavy_spec Γ.zvec hcr
    have hpair : ({v, Γ.heavy Γ.zvec c} : Finset Γ.V) ⊆ Γ.parents c := by
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hvc
      · rw [Finset.mem_singleton.1 ht]; exact hπ
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (f := fun p => (Γ.edges c p : ℝ) * Γ.zvec p)
      fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (hz q).le
    rw [Finset.sum_pair (Ne.symm hp)] at hle
    have h1 : (1 : ℝ) ≤ Γ.edges c v := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hvc).1)
    have h2 : (1 : ℝ) ≤ Γ.edges c (Γ.heavy Γ.zvec c) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hπ).1)
    have hmv := hmax v hvc
    have hpc := parent_child_le hm hx c
    have hch : 0 ≤ ∑ t ∈ Γ.children c, (Γ.edges c t : ℝ) * Γ.zvec t :=
      Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hz q).le
    rw [le_div_iff₀ (hz v)]
    nlinarith [hz v, hz (Γ.heavy Γ.zvec c)]
  mult_pos v c hc := Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hc).1)
  mem_children v c hv hp := by
    have hcr : c ≠ Γ.root := fun h => hv (by rw [← hp, h, heavy_root])
    exact mem_children_of_mem_parents (hp ▸ (heavy_spec Γ.zvec hcr).1)

theorem zvec_le_of_nbr {v w : Γ.V} (hw : w ∈ Γ.nbr v) : Γ.zvec w ≤ √(23 / 5) * Γ.zvec v := by
  have hz := zvec_pos hm hx
  have he : (1 : ℝ) ≤ Γ.edges v w := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (mem_nbr.1 hw)
  calc Γ.zvec w ≤ (Γ.edges v w : ℝ) * Γ.zvec w := by nlinarith [hz w]
    _ ≤ ∑ t ∈ Γ.nbr v, (Γ.edges v t : ℝ) * Γ.zvec t :=
        Finset.single_le_sum (f := fun t => (Γ.edges v t : ℝ) * Γ.zvec t)
          (fun t _ => mul_nonneg (Nat.cast_nonneg _) (hz t).le) hw
    _ ≤ _ := adj_zvec_le hm hx v

theorem ratio_le {v : Γ.V} (hv : v ≠ Γ.root) : (Γ.ratioTree hm hx).ratio v ≤ 23 / 5 := by
  have hz := zvec_pos hm hx
  show √(23 / 5) * Γ.zvec v / Γ.zvec (Γ.heavy Γ.zvec v) ≤ 23 / 5
  have hp := (Finset.mem_filter.1 (heavy_spec Γ.zvec hv).1).1
  have hle := zvec_le_of_nbr hm hx (mem_nbr.2 (by rw [Γ.edges_symm]; exact mem_nbr.1 hp))
  have hsq : √(23 / 5) * √(23 / 5) = 23 / 5 := Real.mul_self_sqrt (by norm_num)
  rw [div_le_iff₀ (hz _)]
  calc √(23 / 5) * Γ.zvec v ≤ √(23 / 5) * (√(23 / 5) * Γ.zvec (Γ.heavy Γ.zvec v)) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = 23 / 5 * Γ.zvec (Γ.heavy Γ.zvec v) := by rw [← mul_assoc, hsq]

omit hm hx in
theorem one_le_splitTerm {q c : Γ.V} (hc : c ∈ Γ.children q) :
    1 ≤ Γ.edges q c * (if Γ.heavy Γ.zvec c = q then 1 else 2) := by
  have he := Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hc).1)
  split_ifs <;> omega

theorem isSplit_of_term {q c : Γ.V} (hc : c ∈ Γ.children q)
    (h : 2 ≤ Γ.edges q c ∨ Γ.heavy Γ.zvec c ≠ q) : (Γ.ratioTree hm hx).IsSplit q := by
  show 2 ≤ ∑ c ∈ Γ.children q, Γ.edges q c * (if Γ.heavy Γ.zvec c = q then 1 else 2)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun c => Γ.edges q c * (if Γ.heavy Γ.zvec c = q then 1 else 2))
    (fun _ _ => Nat.zero_le _) hc)
  have he := Nat.one_le_iff_ne_zero.2 (mem_nbr.1 (Finset.mem_filter.1 hc).1)
  rcases h with h | h
  · split_ifs <;> omega
  · simp only [h, ↓reduceIte]
    omega

theorem isSplit_of_pair {q c c' : Γ.V} (hc : c ∈ Γ.children q) (hc' : c' ∈ Γ.children q)
    (hne : c ≠ c') : (Γ.ratioTree hm hx).IsSplit q := by
  show 2 ≤ ∑ c ∈ Γ.children q, Γ.edges q c * (if Γ.heavy Γ.zvec c = q then 1 else 2)
  have hsub : ({c, c'} : Finset Γ.V) ⊆ Γ.children q := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact hc
    · rw [Finset.mem_singleton.1 ht]; exact hc'
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne]
  have := one_le_splitTerm hc
  have := one_le_splitTerm hc'
  omega

theorem isSplit_of_sum_ne_one {q c : Γ.V} (hc : c ∈ Γ.children q)
    (hne : ∑ t ∈ Γ.children q, Γ.edges q t ^ 2 ≠ 1) : (Γ.ratioTree hm hx).IsSplit q := by
  by_cases h : ∃ c' ∈ Γ.children q, c' ≠ c
  · obtain ⟨c', hc', hne'⟩ := h
    exact isSplit_of_pair hm hx hc hc' hne'.symm
  · push Not at h
    have hC : Γ.children q = {c} := Finset.eq_singleton_iff_unique_mem.2 ⟨hc, h⟩
    rw [hC, Finset.sum_singleton] at hne
    have h0 := mem_nbr.1 (Finset.mem_filter.1 hc).1
    refine isSplit_of_term hm hx hc (Or.inl ?_)
    by_contra hlt
    interval_cases h : Γ.edges q c <;> simp_all

theorem exists_split_of_not_isStable {d : ℕ} (hd : ¬ Γ.IsStable d) :
    ∃ q, Γ.depth q = d ∧ (Γ.ratioTree hm hx).IsSplit q := by
  simp only [IsStable, not_forall] at hd
  obtain ⟨v, w, hv, hw, hvw, hnot⟩ := hd
  have hwc : w ∈ Γ.children v := Finset.mem_filter.2 ⟨mem_nbr.2 hvw, by omega⟩
  by_cases h1 : Γ.edges v w = 1
  · by_cases h2 : ∀ w', Γ.depth w' = d + 1 → Γ.edges v w' ≠ 0 → w' = w
    · have h3 : ¬ ∀ v', Γ.depth v' = d → Γ.edges v' w ≠ 0 → v' = v := fun h3 => hnot ⟨h1, h2, h3⟩
      push Not at h3
      obtain ⟨v', hv', hv'w, hne⟩ := h3
      have hwc' : w ∈ Γ.children v' := Finset.mem_filter.2 ⟨mem_nbr.2 hv'w, by omega⟩
      by_cases hh : Γ.heavy Γ.zvec w = v
      · exact ⟨v', hv', isSplit_of_term hm hx hwc' (Or.inr (by rw [hh]; exact hne.symm))⟩
      · exact ⟨v, hv, isSplit_of_term hm hx hwc (Or.inr hh)⟩
    · push Not at h2
      obtain ⟨w', hw', hvw', hne⟩ := h2
      exact ⟨v, hv, isSplit_of_pair hm hx hwc
        (Finset.mem_filter.2 ⟨mem_nbr.2 hvw', by omega⟩) hne.symm⟩
  · exact ⟨v, hv, isSplit_of_term hm hx hwc (Or.inl (by omega))⟩

theorem false_of_path [Infinite Γ.V] {D : ℕ} (hD : 6 ≤ D) (hP : Γ.IsPath D)
    (hnot : ¬ Γ.IsPath (D + 1))
    (hinst : ∀ d, ¬ Γ.IsPath (d + 1) → ¬ (Γ.IsStable d ∧ Γ.IsStable (d + 1))) : False := by
  set T := Γ.ratioTree hm hx
  choose u hu using exists_depth (Γ := Γ)
  have hroot : ∀ j, 1 ≤ j → u j ≠ T.root := fun j hj h => by
    have := hu j
    rw [show u j = Γ.root from h, depth_root] at this
    omega
  have hpar : ∀ j, j ≤ D → T.parent^[1] (u (j + 1)) = u j := fun j hj =>
    iterate_heavy_eq Γ.zvec hP (by rw [hu]; exact hj) (by rw [hu, hu])
  have hchild : u (D + 1) ∈ Γ.children (u D) := by
    have h := (heavy_spec Γ.zvec (hroot (D + 1) (by omega))).1
    rw [show Γ.heavy Γ.zvec (u (D + 1)) = u D from hpar D le_rfl] at h
    exact mem_children_of_mem_parents h
  have hholds : ∀ j q, Γ.depth q = D + j → T.IsSplit q → T.Holds (u D) j := fun j q hq hs =>
    ⟨q, iterate_heavy_eq Γ.zvec hP (hu D).le (by rw [hu D]; exact hq), hs⟩
  refine RatioTree.false_of_chain (T := T) u hD (fun j hj _ => hroot j hj) (fun j hj hjD => ?_)
    (ratio_le hm hx (hroot 1 le_rfl))
    ⟨u (D + 10), iterate_heavy_eq Γ.zvec hP (hu D).le (by rw [hu, hu])⟩
    (hholds 0 (u D) (hu D) (isSplit_of_sum_ne_one hm hx hchild fun h1 =>
      hnot ((sum_children_eq_one hP (hu D)).2 (by simpa only [children, hu] using h1)))) ?_
  · obtain ⟨c, hC, hc1, hcd⟩ := children_eq hP (w := u j) (by rw [hu]; omega)
    have hcu : c = u (j + 1) := hP.unique (by rw [hcd, hu]; omega) (by rw [hcd, hu, hu])
    subst hcu
    refine ⟨hC, ?_, hpar j (by omega)⟩
    show Γ.edges (u j) (u (j + 1)) = 1
    rw [Γ.edges_symm]
    exact hc1
  · intro j hj hj3
    have hnp : ¬ Γ.IsPath (D + j + 1) := fun h => hnot (h.mono (by omega))
    rcases not_and_or.1 (hinst (D + j) hnp) with h | h
    · obtain ⟨q, hq, hs⟩ := exists_split_of_not_isStable hm hx h
      exact Or.inl (hholds j q hq hs)
    · obtain ⟨q, hq, hs⟩ := exists_split_of_not_isStable hm hx h
      exact Or.inr (hholds (j + 1) q (by omega) hs)

end Series

end RootedGraph


variable {A : Type} [CStarAlgebra A]

namespace MagicUnitary

theorem not_moments_le_six (M : MagicUnitary 6 A) (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    {k : ℕ} (hk : 7 ≤ k) {z : Word 6 → ℂ} (hz : M.IsFirstDifference k z) {x₁ : ℝ}
    (hx₁ : x₁ < 23 / 5) : ¬ ∀ r, (Module.finrank ℂ (M.fixedSpace r) : ℝ) ≤ x₁ ^ r := by
  intro hmom
  obtain ⟨Γ, hwalk, ⟨μ, hμ, hμA⟩, hinst⟩ :=
    jones_2021_bigelowPenneys_2014_principalGraph (M := M) (by norm_num) hΔ hS
  have hm : ∀ r, (Γ.walks (2 * r) Γ.root Γ.root : ℝ) ≤ x₁ ^ r := fun r => by
    have := hmom r
    rwa [hwalk r] at this
  by_cases hfin : Finite Γ.V
  · exact RootedGraph.false_of_finite hm hx₁ μ hμ fun v => by simpa using hμA v
  have hinf : Infinite Γ.V := not_finite_iff_infinite.1 hfin
  have hcat : ∀ r, Module.finrank ℂ (noncrossingSpace 6 r) = catalan r :=
    banicaCollins_2007_proposition_4_1_catalan (by norm_num)
  have hpath : ∀ n, n < k → Γ.IsPath n := by
    intro n
    induction n with
    | zero => exact fun _ => RootedGraph.isPath_zero
    | succ n ih =>
      intro hn
      refine (RootedGraph.isPath_succ_iff (ih (by omega))).2 ?_
      rw [← hwalk, hz.fixedSpace_eq hn, hcat]
  have hP := hpath (k - 1) (by omega)
  refine RootedGraph.false_of_path hm hx₁ (by omega : 6 ≤ k - 1) hP (fun h => ?_) (hinst hinf)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hw := (RootedGraph.isPath_succ_iff hP).1 (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), ← hwalk, ← hcat] at hw
  have hpos : 0 < Module.finrank ℂ (M.fixedSpace k) := by
    rw [hw, hcat, catalan_eq_centralBinom_div]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.centralBinom_pos k) (Nat.succ_dvd_centralBinom k))
      k.succ_pos
  have : Module.Finite ℂ (M.fixedSpace k) := Module.finite_of_finrank_pos hpos
  have heq := Submodule.eq_of_le_of_finrank_eq (M.noncrossingSpace_le_fixedSpace k) hw.symm
  have hz' : (fun I : Word 6 => if I.length = k then z I else 0) ∈ M.fixedSpace k := by
    refine ⟨fun I hI => ?_, fun I hI => by simp [hI]⟩
    simp only [hI, ↓reduceIte, ← hz.fixed I hI]
    exact Finset.sum_congr rfl fun J hJ => by simp [mem_words.1 hJ]
  rw [← heq] at hz'
  obtain ⟨T, hT, hTz⟩ := isNoncrossing_iff.1 hz'.1
  exact hz.not_free ⟨T, hT, fun I hI => by simp [← hTz I hI, hI]⟩

end MagicUnitary

end MaxQSub.General
