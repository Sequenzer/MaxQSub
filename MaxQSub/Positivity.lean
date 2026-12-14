import MaxQSub.Bridge

namespace MaxQSub

open Finset

theorem sum_sum_star_mul_self_eq_zero {A ι κ : Type*} [CStarAlgebra A] [Fintype ι] [Fintype κ]
    (x : ι → κ → A) (h : ∑ i, ∑ j, star (x i j) * x i j = 0) (i : ι) (j : κ) : x i j = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
    Finset.sum_nonneg fun l _ => star_mul_self_nonneg (x k l)).1 h i (Finset.mem_univ i)
  exact star_mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    star_mul_self_nonneg (x i l)).1 hrow j (Finset.mem_univ j))

abbrev Letter := Fin 6 × Fin 6

noncomputable def Spoly : Poly :=
  ∑ x : Letter, ∑ y : Letter, U x.1 x.2 * U y.1 y.2 * U x.1 x.2 * U y.1 y.2

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (N : MagicUnitary A)

def v (x : Letter) : A := N.u x.1 x.2

def comm (x y : Letter) : A := N.v x * N.v y - N.v y * N.v x

theorem eval_Spoly : N.eval Spoly = ∑ x, ∑ y, N.v x * N.v y * N.v x * N.v y := by
  simp [Spoly, eval, v]

theorem sum_v : ∑ x, N.v x = 6 := by
  rw [Fintype.sum_prod_type]
  simp [v, N.row]

theorem v_mul_self (x : Letter) : N.v x * N.v x = N.v x := N.idem x.1 x.2

theorem sum_sandwich (y : Letter) : ∑ x, N.v y * N.v x * N.v y = 6 * N.v y := by
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_v, (Commute.ofNat_right (N.v y) 6).eq, mul_assoc,
    v_mul_self]

theorem sum_sum_sandwich : ∑ x, ∑ y, N.v y * N.v x * N.v y = 36 := by
  rw [Finset.sum_comm]
  simp_rw [sum_sandwich, ← Finset.mul_sum, sum_v]
  norm_num

theorem star_comm_mul_comm (x y : Letter) :
    star (N.comm x y) * N.comm x y = N.v y * N.v x * N.v y - N.v y * N.v x * N.v y * N.v x
      - N.v x * N.v y * N.v x * N.v y + N.v x * N.v y * N.v x := by
  have hv : ∀ z, star (N.v z) = N.v z := fun z => N.star_u z.1 z.2
  calc star (N.comm x y) * N.comm x y
      = N.v y * (N.v x * N.v x) * N.v y - N.v y * N.v x * N.v y * N.v x
        - N.v x * N.v y * N.v x * N.v y + N.v x * (N.v y * N.v y) * N.v x := by
        simp only [comm, star_sub, star_mul, hv]
        noncomm_ring
    _ = _ := by rw [v_mul_self, v_mul_self]

theorem sum_star_comm : ∑ x, ∑ y, star (N.comm x y) * N.comm x y = 2 * (36 - N.eval Spoly) := by
  simp_rw [star_comm_mul_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap : ∑ x, ∑ y, N.v y * N.v x * N.v y * N.v x = ∑ x, ∑ y, N.v x * N.v y * N.v x * N.v y :=
    Finset.sum_comm
  have hfirst : ∑ x, ∑ y, N.v x * N.v y * N.v x = 36 := by
    rw [Finset.sum_comm]
    exact N.sum_sum_sandwich
  rw [hswap, hfirst, N.sum_sum_sandwich, eval_Spoly]
  noncomm_ring

theorem isClassical_of_eval_Spoly (h : N.eval Spoly = 36) : N.IsClassical := by
  intro i j k l
  have hsum := N.sum_star_comm
  rw [h, sub_self, mul_zero] at hsum
  exact sub_eq_zero.1 (sum_sum_star_mul_self_eq_zero N.comm hsum (i, j) (k, l))

theorem eval_Spoly_of_isClassical (h : N.IsClassical) : N.eval Spoly = 36 := by
  have hterm : ∀ x y, N.v x * N.v y * N.v x * N.v y = N.v x * N.v y := fun x y => by
    have hc : N.v y * N.v x = N.v x * N.v y := (h y.1 y.2 x.1 x.2).eq
    rw [mul_assoc (N.v x) (N.v y) (N.v x), hc, ← mul_assoc, v_mul_self, mul_assoc, v_mul_self]
  simp_rw [eval_Spoly, hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_v]
  norm_num

theorem isClassical_iff_eval_Spoly : N.IsClassical ↔ N.eval Spoly = 36 :=
  ⟨N.eval_Spoly_of_isClassical, N.isClassical_of_eval_Spoly⟩

def reindex (σ τ : Equiv.Perm (Fin 6)) : MagicUnitary A where
  u i j := N.u (σ i) (τ j)
  proj _ _ := N.proj _ _
  row i := (Equiv.sum_comp τ (N.u (σ i))).trans (N.row _)
  col j := (Equiv.sum_comp σ (fun i => N.u i (τ j))).trans (N.col _)

theorem eval_act_eq_reindex (σ τ : Equiv.Perm (Fin 6)) (g : Poly) :
    N.eval (act σ τ g) = (N.reindex σ τ).eval g := by
  have : N.eval.comp (act σ τ) = (N.reindex σ τ).eval :=
    FreeAlgebra.hom_ext (funext fun x => by simp [act, eval, reindex])
  exact DFunLike.congr_fun this g

end MagicUnitary

theorem act_act (σ τ σ' τ' : Equiv.Perm (Fin 6)) (g : Poly) :
    act σ τ (act σ' τ' g) = act (σ * σ') (τ * τ') g := by
  have : (act σ τ).comp (act σ' τ') = act (σ * σ') (τ * τ') :=
    FreeAlgebra.hom_ext (funext fun x => by simp [act])
  exact DFunLike.congr_fun this g

theorem act_one (g : Poly) : act 1 1 g = g := by
  have : act 1 1 = AlgHom.id ℂ Poly := FreeAlgebra.hom_ext (funext fun x => by simp [act])
  exact DFunLike.congr_fun this g

theorem exists_conj (f : Poly) :
    ∃ g : Poly, ∀ (B : Type) [CStarAlgebra B] (N : MagicUnitary B), N.eval g = star (N.eval f) := by
  induction f using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap ℂ Poly (star r), fun B _ N => by
    simpa using algebraMap_star_comm (A := B) r⟩
  | grade1 x => exact ⟨FreeAlgebra.ι ℂ x, fun B _ N => by simp [MagicUnitary.eval, N.star_u]⟩
  | mul a b ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨h, hh⟩ := hb
    exact ⟨h * g, fun B _ N => by simp [hg, hh]⟩
  | add a b ha hb =>
    obtain ⟨g, hg⟩ := ha
    obtain ⟨h, hh⟩ := hb
    exact ⟨g + h, fun B _ N => by simp [hg, hh]⟩

def IsSOS {A : Type*} [CStarAlgebra A] (x : A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (y : ι → A), x = ∑ i, star (y i) * y i

namespace MagicUnitary

variable {B : Type} [CStarAlgebra B] (M : MagicUnitary B)

def IsPositiveWitness (b : Poly) : Prop :=
  M.eval b = 0 ∧ (∀ σ τ, act σ τ b = b) ∧
    (∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), IsSOS (N.eval b)) ∧
    ∃ (B' : Type) (_ : CStarAlgebra B') (N : MagicUnitary B'), N.eval b ≠ 0

theorem exists_witness_of_not_isFull (hF : ¬ M.IsFull) :
    ∃ f, M.eval f = 0 ∧ ∃ (B' : Type) (_ : CStarAlgebra B') (N : MagicUnitary B'), N.eval f ≠ 0 := by
  by_contra h
  exact hF fun f hf B' _ N => by_contra fun hne => h ⟨f, hf, B', _, N, hne⟩

theorem exists_positive_witness (hInv : ∀ f, M.eval f = 0 → ∀ σ τ, M.eval (act σ τ f) = 0)
    (hF : ¬ M.IsFull) : ∃ b, M.IsPositiveWitness b := by
  obtain ⟨f, hf, B₀, _, N₀, hN₀⟩ := M.exists_witness_of_not_isFull hF
  obtain ⟨g, hg⟩ := exists_conj f
  let b := ∑ σ, ∑ τ, act σ τ (g * f)
  have heval : ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), N.eval b =
      ∑ σ, ∑ τ, star ((N.reindex σ τ).eval f) * (N.reindex σ τ).eval f := fun B' _ N => by
    simp only [b, map_sum, eval_act_eq_reindex, map_mul, hg]
  have hsos : ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), IsSOS (N.eval b) :=
    fun B' _ N => ⟨_, inferInstance, fun p : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 6) =>
      (N.reindex p.1 p.2).eval f, by rw [heval, Fintype.sum_prod_type]⟩
  refine ⟨b, ?_, fun σ τ => ?_, hsos, B₀, _, N₀, ?_⟩
  · simp only [b, map_sum]
    exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ =>
      hInv _ (by rw [map_mul, hf, mul_zero]) σ τ
  · simp only [b, map_sum, act_act]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun σ' =>
      Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun τ' => by simp
  · intro h0
    rw [heval] at h0
    have := sum_sum_star_mul_self_eq_zero (fun σ τ => (N₀.reindex σ τ).eval f) h0 1 1
    rw [← eval_act_eq_reindex, act_one] at this
    exact hN₀ this

theorem isClassical_or_isFull_of_criterion
    (hInv : ∀ f, M.eval f = 0 → ∀ σ τ, M.eval (act σ τ f) = 0)
    (hcrit : ∀ b, M.IsPositiveWitness b → M.eval Spoly = 36) : M.IsClassical ∨ M.IsFull := by
  by_cases hF : M.IsFull
  · exact Or.inr hF
  obtain ⟨b, hb⟩ := M.exists_positive_witness hInv hF
  exact Or.inl (M.isClassical_of_eval_Spoly (hcrit b hb))

end MagicUnitary

abbrev Q := Fin 6 × Fin 6 × Fin 6 × Fin 6

def ix (r : Q) : Fin 4 → Fin 6 := ![r.1, r.2.1, r.2.2.1, r.2.2.2]

def pq (σ : Equiv.Perm (Fin 6)) (r : Q) : Q := (σ r.1, σ r.2.1, σ r.2.2.1, σ r.2.2.2)

def same (a b : Fin 6) : ℂ := if a = b then 1 else 0

def eqF (F : Finset (Fin 4 × Fin 4)) (r : Q) : ℂ := ∏ p ∈ F, same (ix r p.1) (ix r p.2)

def pairs : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

def cross : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3)}

theorem cross_mem : cross ∈ pairs.powerset := by decide

theorem same_smul {A : Type*} [CStarAlgebra A] (a b : Fin 6) (x : A) :
    same a b • x = if a = b then x else 0 := by
  unfold same
  split_ifs <;> simp

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (N : MagicUnitary A)

def word (r c : Q) : A :=
  N.u r.1 c.1 * N.u r.2.1 c.2.1 * N.u r.2.2.1 c.2.2.1 * N.u r.2.2.2 c.2.2.2

def pair (χ ψ : Q → ℂ) : A := ∑ r, ∑ c, (χ r * ψ c) • N.word r c

theorem row_mul (a c c' : Fin 6) : N.u a c * N.u a c' = if c = c' then N.u a c else 0 := by
  split_ifs with h
  · rw [h, N.idem]
  · exact N.row_orth a h

theorem row_mul_assoc (X : A) (a c c' : Fin 6) :
    X * N.u a c * N.u a c' = if c = c' then X * N.u a c else 0 := by
  rw [mul_assoc, row_mul]
  split_ifs <;> simp

set_option maxHeartbeats 1000000 in
theorem eqF_row_fixed (F : Finset (Fin 4 × Fin 4)) (hF : F ∈ pairs.powerset) (hx : F ≠ cross)
    (c : Q) : ∑ r, eqF F r • N.word r c = eqF F c • 1 := by
  simp only [pairs] at hF
  fin_cases hF
  all_goals first
    | exact absurd rfl hx
    | (simp only [Fintype.sum_prod_type, eqF, word, ix, Fin.isValue]
       simp [mul_smul, same_smul, Finset.sum_ite_irrel, ← Finset.mul_sum, ← Finset.sum_mul, N.col,
          row_mul_assoc, row_mul, Finset.sum_ite_eq]
       try split_ifs <;> simp_all)

theorem word_transpose (r c : Q) : N.transpose.word c r = N.word r c := rfl

theorem eqF_col_fixed (F : Finset (Fin 4 × Fin 4)) (hF : F ∈ pairs.powerset) (hx : F ≠ cross)
    (r : Q) : ∑ c, eqF F c • N.word r c = eqF F r • 1 := by
  simpa only [word_transpose] using N.transpose.eqF_row_fixed F hF hx r

theorem pair_eqF_left (F : Finset (Fin 4 × Fin 4)) (hF : F ∈ pairs.powerset) (hx : F ≠ cross)
    (ψ : Q → ℂ) : N.pair (eqF F) ψ = (∑ c, eqF F c * ψ c) • 1 := by
  rw [pair, Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_comm (eqF F _) (ψ c), mul_smul, ← Finset.smul_sum, N.eqF_row_fixed F hF hx]

theorem pair_eqF_right (χ : Q → ℂ) (F : Finset (Fin 4 × Fin 4)) (hF : F ∈ pairs.powerset)
    (hx : F ≠ cross) : N.pair χ (eqF F) = (∑ r, χ r * eqF F r) • 1 := by
  rw [pair, Finset.sum_smul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [mul_smul, ← Finset.smul_sum, N.eqF_col_fixed F hF hx]

theorem pair_cross : N.pair (eqF cross) (eqF cross) = N.eval Spoly := by
  rw [eval_Spoly]
  simp only [pair, Fintype.sum_prod_type, eqF, cross, word, ix, v, Fin.isValue]
  simp [mul_smul, same_smul, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem pair_linear_left {ι : Type*} (s : Finset ι) (a : ι → ℂ) (e : ι → Q → ℂ) (χ ψ : Q → ℂ)
    (h : ∀ r, χ r = ∑ i ∈ s, a i * e i r) : N.pair χ ψ = ∑ i ∈ s, a i • N.pair (e i) ψ := by
  simp_rw [pair, h, Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, mul_assoc, mul_smul]
  exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm

theorem pair_linear_right {ι : Type*} (s : Finset ι) (b : ι → ℂ) (e : ι → Q → ℂ) (χ ψ : Q → ℂ)
    (h : ∀ c, ψ c = ∑ i ∈ s, b i * e i c) : N.pair χ ψ = ∑ i ∈ s, b i • N.pair χ (e i) := by
  simp_rw [pair, h, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, mul_left_comm (χ _), mul_smul]
  exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm

end MagicUnitary

def InSpan (χ : Q → ℂ) : Prop :=
  ∃ a : Finset (Fin 4 × Fin 4) → ℂ, ∀ r, χ r = ∑ F ∈ pairs.powerset, a F * eqF F r

theorem pair_eq_of_inSpan {χ ψ : Q → ℂ} (hχ : InSpan χ) (hψ : InSpan ψ) :
    ∃ α β : ℂ, ∀ (A : Type) [CStarAlgebra A] (N : MagicUnitary A),
      N.pair χ ψ = α • 1 + β • N.eval Spoly := by
  obtain ⟨a, ha⟩ := hχ
  obtain ⟨b, hb⟩ := hψ
  refine ⟨∑ F ∈ pairs.powerset.erase cross, a F * ∑ c, eqF F c * ψ c +
      a cross * ∑ F ∈ pairs.powerset.erase cross, b F * ∑ r, eqF cross r * eqF F r,
    a cross * b cross, fun A _ N => ?_⟩
  have hleft : ∀ F ∈ pairs.powerset.erase cross, N.pair (eqF F) ψ = (∑ c, eqF F c * ψ c) • 1 :=
    fun F hF => N.pair_eqF_left F (Finset.mem_of_mem_erase hF) (Finset.ne_of_mem_erase hF) ψ
  have hright : ∀ F ∈ pairs.powerset.erase cross,
      N.pair (eqF cross) (eqF F) = (∑ r, eqF cross r * eqF F r) • 1 :=
    fun F hF => N.pair_eqF_right _ F (Finset.mem_of_mem_erase hF) (Finset.ne_of_mem_erase hF)
  rw [N.pair_linear_left _ a eqF χ ψ ha, ← Finset.add_sum_erase _ _ cross_mem,
    N.pair_linear_right _ b eqF _ ψ hb, ← Finset.add_sum_erase _ _ cross_mem, N.pair_cross,
    Finset.sum_congr rfl fun F hF => congrArg (fun x => b F • x) (hright F hF),
    Finset.sum_congr rfl fun F hF => congrArg (fun x => a F • x) (hleft F hF)]
  simp_rw [smul_smul, ← Finset.sum_smul]
  module

def pattern (r : Q) : Finset (Fin 4 × Fin 4) := pairs.filter fun p => ix r p.1 = ix r p.2

theorem pq_mul (π σ : Equiv.Perm (Fin 6)) (r : Q) : pq (π * σ) r = pq π (pq σ r) := rfl

theorem pq_injective (π : Equiv.Perm (Fin 6)) : Function.Injective (pq π) := by
  intro r r' h
  simpa [pq, Prod.ext_iff] using h

theorem exists_pq_of_pattern {r r' : Q} (h : pattern r = pattern r') : ∃ σ, pq σ r' = r := by
  have hpair : ∀ p ∈ pairs, (ix r p.1 = ix r p.2 ↔ ix r' p.1 = ix r' p.2) := fun p hp => by
    simpa [pattern, hp] using congrArg (p ∈ ·) h
  have hcases : ∀ i j : Fin 4, (i, j) ∈ pairs ∨ (j, i) ∈ pairs ∨ i = j := by decide
  have key : ∀ i j : Fin 4, (ix r i = ix r j ↔ ix r' i = ix r' j) := by
    intro i j
    rcases hcases i j with h | h | rfl
    · exact hpair _ h
    · exact eq_comm.trans ((hpair _ h).trans eq_comm)
    · exact iff_of_true rfl rfl
  obtain ⟨σ, hσ⟩ := exists_perm_of_compatible (List.ofFn fun i => (ix r i, ix r' i))
    fun x hx y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      exact key i j
  have hi : ∀ i, σ (ix r' i) = ix r i := fun i => hσ _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have h3 := hi 3
  simp only [ix, Matrix.cons_val] at h0 h1 h2 h3
  exact ⟨σ, by simp [pq, h0, h1, h2, h3]⟩

def patternFactor (E : Finset (Fin 4 × Fin 4)) (r : Q) (p : Fin 4 × Fin 4) : ℂ :=
  (if p ∈ E then 1 else -1) * same (ix r p.1) (ix r p.2) + if p ∈ E then 0 else 1

theorem patternFactor_eq (E : Finset (Fin 4 × Fin 4)) (r : Q) (p : Fin 4 × Fin 4) :
    patternFactor E r p = if (p ∈ E ↔ ix r p.1 = ix r p.2) then 1 else 0 := by
  unfold patternFactor same
  by_cases hp : p ∈ E <;> by_cases he : ix r p.1 = ix r p.2 <;> simp [hp, he]

theorem prod_patternFactor {E : Finset (Fin 4 × Fin 4)} (hE : E ⊆ pairs) (r : Q) :
    ∏ p ∈ pairs, patternFactor E r p = if pattern r = E then 1 else 0 := by
  simp_rw [patternFactor_eq, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    ext p
    by_cases hp : p ∈ pairs
    · simp [pattern, hp, (h p hp).symm]
    · have hpE : p ∉ E := fun h' => hp (hE h')
      simp [pattern, hp, hpE]
  · rintro rfl p hp
    simp [pattern, hp]

theorem prod_patternFactor_expand (E : Finset (Fin 4 × Fin 4)) (r : Q) :
    ∏ p ∈ pairs, patternFactor E r p = ∑ F ∈ pairs.powerset,
      ((∏ p ∈ F, if p ∈ E then (1 : ℂ) else -1) * ∏ p ∈ pairs \ F, if p ∈ E then (0 : ℂ) else 1) *
        eqF F r := by
  simp only [patternFactor]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_mul_distrib, eqF]
  ring

theorem inSpan_of_invariant {χ : Q → ℂ} (hχ : ∀ π r, χ (pq π r) = χ r) : InSpan χ := by
  classical
  let val : Finset (Fin 4 × Fin 4) → ℂ := fun E => if h : ∃ r, pattern r = E then χ h.choose else 0
  have hval : ∀ r, val (pattern r) = χ r := fun r => by
    have h : ∃ r', pattern r' = pattern r := ⟨r, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_pq_of_pattern h.choose_spec.symm
    have hv : val (pattern r) = χ h.choose := dite_eq_left h
    exact hv.trans ((hχ σ _).symm.trans (congrArg χ hσ))
  refine ⟨fun F => ∑ E ∈ pairs.powerset, val E *
      ((∏ p ∈ F, if p ∈ E then (1 : ℂ) else -1) * ∏ p ∈ pairs \ F, if p ∈ E then (0 : ℂ) else 1),
    fun r => ?_⟩
  have hsum : χ r = ∑ E ∈ pairs.powerset, val E * ∏ p ∈ pairs, patternFactor E r p := by
    rw [Finset.sum_congr rfl fun E hE => by rw [prod_patternFactor (Finset.mem_powerset.1 hE)]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_powerset]
    have hsub : pattern r ⊆ pairs := Finset.filter_subset _ _
    simp only [hsub, ↓reduceIte, hval]
  rw [hsum]
  simp_rw [prod_patternFactor_expand, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun E _ => by ring

def orbitCount (R r : Q) : ℂ := ((Finset.univ.filter fun σ : Equiv.Perm (Fin 6) => pq σ R = r).card : ℂ)

theorem orbitCount_invariant (R : Q) (π : Equiv.Perm (Fin 6)) (r : Q) :
    orbitCount R (pq π r) = orbitCount R r := by
  unfold orbitCount
  congr 1
  symm
  exact Finset.card_equiv (Equiv.mulLeft π) fun σ => by
    simp [pq_mul, (pq_injective π).eq_iff]

theorem sum_perm_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (R : Q) (G : Q → M) :
    ∑ σ, G (pq σ R) = ∑ r, orbitCount R r • G r := by
  rw [← Finset.sum_fiberwise' Finset.univ (fun σ => pq σ R) G]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_const, orbitCount, Nat.cast_smul_eq_nsmul]

theorem sum_perm_word {A : Type*} [CStarAlgebra A] (N : MagicUnitary A) (R C : Q) :
    ∑ σ, ∑ τ, N.word (pq σ R) (pq τ C) = N.pair (orbitCount R) (orbitCount C) := by
  have hcol : ∀ r, ∑ τ, N.word r (pq τ C) = ∑ c, orbitCount C c • N.word r c :=
    fun r => sum_perm_eq C (N.word r)
  rw [sum_perm_eq R fun r => ∑ τ, N.word r (pq τ C)]
  simp_rw [hcol, MagicUnitary.pair, Finset.smul_sum, smul_smul]

theorem average_word (R C : Q) : ∃ α β : ℂ, ∀ (A : Type) [CStarAlgebra A] (N : MagicUnitary A),
    ∑ σ, ∑ τ, N.word (pq σ R) (pq τ C) = α • 1 + β • N.eval Spoly := by
  obtain ⟨α, β, h⟩ := pair_eq_of_inSpan (inSpan_of_invariant (orbitCount_invariant R))
    (inSpan_of_invariant (orbitCount_invariant C))
  exact ⟨α, β, fun A _ N => (sum_perm_word N R C).trans (h A N)⟩

abbrev L4 := Letter × Letter × Letter × Letter

noncomputable def quad (T : Letter → Letter → ℂ) : Poly := ∑ x, ∑ y, T x y • (U x.1 x.2 * U y.1 y.2)

noncomputable def quadStar (T : Letter → Letter → ℂ) : Poly :=
  ∑ x, ∑ y, starRingEnd ℂ (T x y) • (U y.1 y.2 * U x.1 x.2)

def coef (T : Letter → Letter → ℂ) (k : L4) : ℂ := starRingEnd ℂ (T k.1 k.2.2.1) * T k.2.1 k.2.2.2

def rowsOf (k : L4) : Q := (k.2.2.1.1, k.1.1, k.2.1.1, k.2.2.2.1)

def colsOf (k : L4) : Q := (k.2.2.1.2, k.1.2, k.2.1.2, k.2.2.2.2)

theorem sum_L4 {M : Type*} [AddCommMonoid M] (g : L4 → M) :
    ∑ k, g k = ∑ x', ∑ x, ∑ y', ∑ y, g (x', x, y', y) := by
  simp only [Fintype.sum_prod_type]

namespace MagicUnitary

variable {A : Type*} [CStarAlgebra A] (N : MagicUnitary A)

theorem eval_quad (T : Letter → Letter → ℂ) :
    N.eval (quad T) = ∑ x, ∑ y, T x y • (N.v x * N.v y) := by
  simp [quad, eval, v]

theorem eval_quadStar (T : Letter → Letter → ℂ) : N.eval (quadStar T) = star (N.eval (quad T)) := by
  rw [eval_quad]
  simp only [star_sum, star_smul, star_mul, v, N.star_u, Complex.star_def, quadStar, map_sum,
    map_smul, map_mul]
  simp [eval]

theorem eval_reindex_quad_sq (T : Letter → Letter → ℂ) (σ τ : Equiv.Perm (Fin 6)) :
    (N.reindex σ τ).eval (quadStar T * quad T) =
      ∑ k : L4, coef T k • N.word (pq σ (rowsOf k)) (pq τ (colsOf k)) := by
  have hstar : (N.reindex σ τ).eval (quadStar T) =
      ∑ x', ∑ y', starRingEnd ℂ (T x' y') • ((N.reindex σ τ).v y' * (N.reindex σ τ).v x') := by
    simp [quadStar, eval, v]
  rw [map_mul, hstar, eval_quad, sum_L4, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_smul_comm]
  simp only [coef, rowsOf, colsOf, word, pq, v, reindex, mul_assoc]

theorem eval_sum_act (p : Poly) :
    N.eval (∑ σ, ∑ τ, act σ τ p) = ∑ σ, ∑ τ, (N.reindex σ τ).eval p := by
  simp only [map_sum, eval_act_eq_reindex]

theorem eval_sum_act_quad (T : Letter → Letter → ℂ) :
    N.eval (∑ σ, ∑ τ, act σ τ (quadStar T * quad T)) =
      ∑ σ, ∑ τ, ∑ k : L4, coef T k • N.word (pq σ (rowsOf k)) (pq τ (colsOf k)) :=
  (N.eval_sum_act _).trans (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    N.eval_reindex_quad_sq T σ τ)

end MagicUnitary

theorem sum_swap3 {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : α → β → γ → M) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

theorem eval_witness_quad (T : Letter → Letter → ℂ) :
    ∃ α β : ℂ, ∀ (A : Type) [CStarAlgebra A] (N : MagicUnitary A),
      N.eval (∑ σ, ∑ τ, act σ τ (quadStar T * quad T)) = α • 1 + β • N.eval Spoly := by
  choose α β hαβ using average_word
  refine ⟨∑ k : L4, coef T k * α (rowsOf k) (colsOf k),
    ∑ k : L4, coef T k * β (rowsOf k) (colsOf k), fun A _ N => ?_⟩
  have hterm : ∀ k : L4, ∑ σ, ∑ τ, coef T k • N.word (pq σ (rowsOf k)) (pq τ (colsOf k)) =
      (coef T k * α (rowsOf k) (colsOf k)) • (1 : A) +
        (coef T k * β (rowsOf k) (colsOf k)) • N.eval Spoly := fun k => by
    rw [Finset.sum_congr rfl fun σ _ => (Finset.smul_sum ..).symm, ← Finset.smul_sum,
      hαβ (rowsOf k) (colsOf k) A N, smul_add, smul_smul, smul_smul]
  rw [N.eval_sum_act_quad, sum_swap3, Finset.sum_congr rfl fun k _ => hterm k,
    Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]

namespace MagicUnitary

variable {B : Type} [CStarAlgebra B] (M : MagicUnitary B)

theorem isClassical_of_spoly_form
    (hInv : ∀ f, M.eval f = 0 → ∀ σ τ, M.eval (act σ τ f) = 0) (hS : M.ContainsSym) {f g : Poly}
    (hg : ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), N.eval g = star (N.eval f))
    {α β : ℂ} (hform : ∀ (A : Type) [CStarAlgebra A] (N : MagicUnitary A),
      N.eval (∑ σ, ∑ τ, act σ τ (g * f)) = α • 1 + β • N.eval Spoly)
    (hf : M.eval f = 0)
    (hne : ∃ (B' : Type) (_ : CStarAlgebra B') (N : MagicUnitary B'), N.eval f ≠ 0) :
    M.IsClassical := by
  obtain ⟨B₀, _, N₀, hN₀⟩ := hne
  have hMb : M.eval (∑ σ, ∑ τ, act σ τ (g * f)) = 0 := by
    rw [M.eval_sum_act]
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
    rw [← eval_act_eq_reindex]
    exact hInv _ (by rw [map_mul, hf, mul_zero]) σ τ
  have hclassical : α + β * 36 = 0 := by
    have h1 := hform ℂ (perm 1)
    rw [hS _ hMb 1, (perm 1).eval_Spoly_of_isClassical fun _ _ _ _ => Commute.all _ _,
      smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact h1.symm
  have hN₀b : N₀.eval (∑ σ, ∑ τ, act σ τ (g * f)) ≠ 0 := by
    rw [N₀.eval_sum_act]
    intro h0
    have hsq : ∀ σ τ, (N₀.reindex σ τ).eval (g * f) =
        star ((N₀.reindex σ τ).eval f) * (N₀.reindex σ τ).eval f :=
      fun σ τ => by rw [map_mul, hg]
    simp only [hsq] at h0
    have h11 := sum_sum_star_mul_self_eq_zero (fun σ τ => (N₀.reindex σ τ).eval f) h0 1 1
    rw [← eval_act_eq_reindex, act_one] at h11
    exact hN₀ h11
  have hβ : β ≠ 0 := by
    rintro rfl
    have hα : α = 0 := by simpa using hclassical
    exact hN₀b (by rw [hform B₀ N₀, hα, zero_smul, zero_smul, add_zero])
  have hα : α = -(β * 36) := by linear_combination hclassical
  have hM := hform B M
  rw [hMb, hα] at hM
  have h36 : (36 : B) = (36 : ℂ) • (1 : B) := by rw [Algebra.smul_def, mul_one, map_ofNat]
  have hzero : β • (M.eval Spoly - 36) = 0 := by
    rw [hM, h36]
    module
  exact M.isClassical_of_eval_Spoly (sub_eq_zero.1 ((smul_eq_zero.1 hzero).resolve_left hβ))

theorem isClassical_of_quad_relation
    (hInv : ∀ f, M.eval f = 0 → ∀ σ τ, M.eval (act σ τ f) = 0) (hS : M.ContainsSym)
    (T : Letter → Letter → ℂ) (hf : M.eval (quad T) = 0)
    (hne : ∃ (B' : Type) (_ : CStarAlgebra B') (N : MagicUnitary B'), N.eval (quad T) ≠ 0) :
    M.IsClassical := by
  obtain ⟨α, β, hform⟩ := eval_witness_quad T
  exact M.isClassical_of_spoly_form hInv hS (fun B' _ N => N.eval_quadStar T) hform hf hne

theorem counterexample_eval_Spoly_ne (hC : ¬ M.IsClassical) : M.eval Spoly ≠ 36 :=
  fun h => hC (M.isClassical_of_eval_Spoly h)

theorem counterexample_kills_no_quad (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    (hC : ¬ M.IsClassical) (T : Letter → Letter → ℂ) (hf : M.eval (quad T) = 0) :
    ∀ (B' : Type) [CStarAlgebra B'] (N : MagicUnitary B'), N.eval (quad T) = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨B', _, N, hN⟩ := hne
  exact hC (M.isClassical_of_quad_relation (fun f hf σ τ => M.eval_act hΔ hS σ τ hf) hS T hf
    ⟨B', _, N, hN⟩)

end MagicUnitary

end MaxQSub
