import Mathlib.Algebra.BigOperators.Finprod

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

end MaxQSub.General
