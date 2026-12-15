import MaxQSub.General.Cited.HaarState.Existence

namespace MaxQSub.General

open Matrix

variable {N : ℕ} {A : Type*} [CStarAlgebra A]

theorem sum_snoc {E : Type*} [AddCommMonoid E] {k : ℕ} (f : (Fin (k + 1) → Fin N) → E) :
    ∑ j, f j = ∑ a : Fin N, ∑ j : Fin k → Fin N, f (Fin.snoc j a) := by
  rw [← (Fin.snocEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  rfl

namespace MagicUnitary

variable (M : MagicUnitary N A)

def unitaryMatrix (k : ℕ) : Matrix (Fin k → Fin N) (Fin k → Fin N) A :=
  Matrix.of fun g h => M.coeff (List.ofFn g) (List.ofFn h)

theorem conjTranspose_unitaryMatrix_mul (k : ℕ) :
    (M.unitaryMatrix k)ᴴ * M.unitaryMatrix k = 1 := by
  ext g h
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, unitaryMatrix, of_apply]
  rw [← sum_words_eq_sum_ofFn k fun L => star (M.coeff L (List.ofFn g)) * M.coeff L (List.ofFn h),
    M.sum_star_coeff_mul_coeff (by simp) (by simp), Matrix.one_apply]
  simp [List.ofFn_inj]

theorem unitaryMatrix_mul_conjTranspose (k : ℕ) :
    M.unitaryMatrix k * (M.unitaryMatrix k)ᴴ = 1 := by
  ext g h
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, unitaryMatrix, of_apply]
  rw [← sum_words_eq_sum_ofFn k fun L => M.coeff (List.ofFn g) L * star (M.coeff (List.ofFn h) L),
    M.sum_coeff_mul_star_coeff_right (by simp) (by simp), Matrix.one_apply]
  simp [List.ofFn_inj]

theorem coeff_snoc {k : ℕ} (g j : Fin k → Fin N) (a b : Fin N) :
    M.coeff (List.ofFn (Fin.snoc g a : Fin (k + 1) → Fin N))
      (List.ofFn (Fin.snoc j b : Fin (k + 1) → Fin N)) =
      M.coeff (List.ofFn g) (List.ofFn j) * M.u a b := by
  rw [ofFn_snoc, ofFn_snoc, M.coeff_append (by simp)]
  simp [coeff]

end MagicUnitary

abbrev Level := Bool × ℕ

def Level.next : Level → Level
  | (false, k) => (true, k + 1)
  | (true, k) => (false, k)

def level : ℕ → Level
  | 0 => (false, 0)
  | r + 1 => (level r).next

theorem level_two_mul (k : ℕ) : level (2 * k) = (false, k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [level, ih, Level.next]

theorem level_two_mul_add_one (k : ℕ) : level (2 * k + 1) = (true, k + 1) := by
  simp only [level, level_two_mul, Level.next]

variable (N) in
abbrev HomMat (ℓ ℓ' : Level) := Matrix (Fin ℓ'.2 → Fin N) (Fin ℓ.2 → Fin N) ℂ

def lastLetter {k : ℕ} (g : Fin k → Fin N) : Option (Fin N) :=
  if h : 0 < k then some (g ⟨k - 1, by omega⟩) else none

theorem lastLetter_succ {k : ℕ} (g : Fin (k + 1) → Fin N) : lastLetter g = some (g (Fin.last k)) := by
  simp [lastLetter, Fin.last]

def DiagLast {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) : Prop :=
  ∀ g h, T g h ≠ 0 → lastLetter g = lastLetter h

theorem DiagLast.mul {a b c : ℕ} {T : Matrix (Fin c → Fin N) (Fin b → Fin N) ℂ}
    {S : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ} (hT : DiagLast T) (hS : DiagLast S) :
    DiagLast (T * S) := fun g h hgh => by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgh
  exact (hT g j (left_ne_zero_of_mul hj)).trans (hS j h (right_ne_zero_of_mul hj))

theorem DiagLast.conjTranspose {a b : ℕ} {T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ}
    (hT : DiagLast T) : DiagLast Tᴴ := fun g h hgh =>
  (hT h g fun e => hgh (by simp [conjTranspose_apply, e])).symm

theorem diagLast_one {k : ℕ} : DiagLast (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) :=
  fun g h hgh => by
    by_contra hne
    exact hgh (Matrix.one_apply_ne fun e => hne (by rw [e]))

def extendRect {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    Matrix (Fin (b + 1) → Fin N) (Fin (a + 1) → Fin N) ℂ :=
  Matrix.of fun g h => if g (Fin.last b) = h (Fin.last a) then T (Fin.init g) (Fin.init h) else 0

theorem extendRect_mul {a b c : ℕ} (T : Matrix (Fin c → Fin N) (Fin b → Fin N) ℂ)
    (S : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    extendRect (T * S) = extendRect T * extendRect S := by
  ext g h
  simp only [extendRect, of_apply, Matrix.mul_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_snoc]
  simp only [Fin.snoc_last, Fin.init_snoc]
  by_cases hl : g (Fin.last c) = h (Fin.last a)
  · rw [ite_eq_left hl, Finset.sum_eq_single (g (Fin.last c)) (fun x _ hx => by simp [Ne.symm hx])
      (by simp)]
    simp [hl]
  · rw [ite_eq_right hl]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) hl
    · rfl
    · rfl

theorem extendRect_one {k : ℕ} :
    extendRect (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) = 1 := by
  ext g h
  simp only [extendRect, of_apply, Matrix.one_apply]
  by_cases hl : g (Fin.last k) = h (Fin.last k)
  · by_cases hi : Fin.init g = Fin.init h
    · rw [ite_eq_left hl, ite_eq_left hi,
        ite_eq_left (by rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self h, hi, hl])]
    · rw [ite_eq_left hl, ite_eq_right hi, ite_eq_right fun e => hi (by rw [e])]
  · rw [ite_eq_right hl, ite_eq_right fun e => hl (by rw [e])]

theorem extendRect_conjTranspose {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    extendRect Tᴴ = (extendRect T)ᴴ := by
  ext g h
  simp only [extendRect, of_apply, conjTranspose_apply]
  by_cases hl : g (Fin.last a) = h (Fin.last b)
  · rw [ite_eq_left hl, ite_eq_left hl.symm]
  · rw [ite_eq_right hl, ite_eq_right fun e => hl e.symm, star_zero]

theorem extendRect_add {a b : ℕ} (T S : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    extendRect (T + S) = extendRect T + extendRect S := by
  ext g h
  simp only [extendRect, of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem extendRect_smul {a b : ℕ} (c : ℂ) (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    extendRect (c • T) = c • extendRect T := by
  ext g h
  simp only [extendRect, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem diagLast_extendRect {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    DiagLast (extendRect T) := fun g h hgh => by
  simp only [extendRect, of_apply] at hgh
  split_ifs at hgh with hl
  · rw [lastLetter_succ, lastLetter_succ, hl]
  · exact absurd rfl hgh

def tensorX : (ℓ ℓ' : Level) → HomMat N ℓ ℓ' → HomMat N ℓ.next ℓ'.next
  | (false, _), (false, _), T => extendRect T
  | (true, _), (true, _), T => T
  | (false, _), (true, _), _ => 0
  | (true, _), (false, _), _ => 0

namespace MagicUnitary

variable (M : MagicUnitary N A)

def homSpace (ℓ ℓ' : Level) : Submodule ℂ (HomMat N ℓ ℓ') where
  carrier := {T | M.unitaryMatrix ℓ'.2 * T.map (algebraMap ℂ A) =
    T.map (algebraMap ℂ A) * M.unitaryMatrix ℓ.2 ∧ (ℓ.1 = true → DiagLast T)}
  zero_mem' := ⟨by simp, fun _ g h hgh => absurd rfl hgh⟩
  add_mem' {T S} hT hS := by
    refine ⟨?_, fun ho g h hgh => ?_⟩
    · rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, hT.1, hS.1]
    · by_cases hTg : T g h = 0
      · exact hS.2 ho g h (by simpa [hTg] using hgh)
      · exact hT.2 ho g h hTg
  smul_mem' c T hT := by
    refine ⟨?_, fun ho g h hgh => hT.2 ho g h fun e => hgh (by simp [e])⟩
    have : (c • T).map (algebraMap ℂ A) = c • T.map (algebraMap ℂ A) := by
      ext g h
      simp [Algebra.smul_def]
    rw [this, Matrix.mul_smul, Matrix.smul_mul, hT.1]

theorem mul_mem_homSpace {ℓ ℓ' ℓ'' : Level} (h₁ : ℓ.1 = ℓ'.1) {T : HomMat N ℓ' ℓ''}
    {S : HomMat N ℓ ℓ'} (hT : T ∈ M.homSpace ℓ' ℓ'') (hS : S ∈ M.homSpace ℓ ℓ') :
    T * S ∈ M.homSpace ℓ ℓ'' := by
  refine ⟨?_, fun ho => (hT.2 (h₁ ▸ ho)).mul (hS.2 ho)⟩
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hT.1, Matrix.mul_assoc, hS.1, Matrix.mul_assoc]

theorem conjTranspose_mem_homSpace {ℓ ℓ' : Level} (h₁ : ℓ.1 = ℓ'.1) {T : HomMat N ℓ ℓ'}
    (hT : T ∈ M.homSpace ℓ ℓ') : Tᴴ ∈ M.homSpace ℓ' ℓ := by
  refine ⟨?_, fun ho => (hT.2 (h₁ ▸ ho)).conjTranspose⟩
  have hstar := congrArg conjTranspose hT.1
  rw [conjTranspose_mul, conjTranspose_mul] at hstar
  have hmap : (Tᴴ).map (algebraMap ℂ A) = (T.map (algebraMap ℂ A))ᴴ := by
    ext g h
    simp only [Matrix.map_apply, conjTranspose_apply]
    exact algebraMap_star_comm _
  rw [hmap]
  calc M.unitaryMatrix ℓ.2 * (T.map (algebraMap ℂ A))ᴴ
      = M.unitaryMatrix ℓ.2 * ((T.map (algebraMap ℂ A))ᴴ * (M.unitaryMatrix ℓ'.2)ᴴ) *
          M.unitaryMatrix ℓ'.2 := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, M.conjTranspose_unitaryMatrix_mul, Matrix.mul_one]
    _ = (T.map (algebraMap ℂ A))ᴴ * M.unitaryMatrix ℓ'.2 := by
        rw [hstar, ← Matrix.mul_assoc, M.unitaryMatrix_mul_conjTranspose, Matrix.one_mul]

theorem one_mem_homSpace (ℓ : Level) : (1 : HomMat N ℓ ℓ) ∈ M.homSpace ℓ ℓ :=
  ⟨by simp, fun _ => diagLast_one⟩

theorem extendRect_intertwines {a b : ℕ} {T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ}
    (hT : M.unitaryMatrix b * T.map (algebraMap ℂ A) = T.map (algebraMap ℂ A) * M.unitaryMatrix a) :
    M.unitaryMatrix (b + 1) * (extendRect T).map (algebraMap ℂ A) =
      (extendRect T).map (algebraMap ℂ A) * M.unitaryMatrix (a + 1) := by
  ext g h
  rw [← Fin.snoc_init_self g, ← Fin.snoc_init_self h]
  have hgh := congrFun (congrFun hT (Fin.init g)) (Fin.init h)
  simp only [Matrix.mul_apply, Matrix.map_apply, unitaryMatrix, of_apply] at hgh ⊢
  rw [sum_snoc, sum_snoc]
  simp only [extendRect, of_apply, Fin.snoc_last, Fin.init_snoc, M.coeff_snoc]
  rw [Finset.sum_eq_single (h (Fin.last a)) (fun x _ hx => Finset.sum_eq_zero fun j _ => by
      simp [hx]) (by simp),
    Finset.sum_eq_single (g (Fin.last b)) (fun x _ hx => Finset.sum_eq_zero fun j _ => by
      simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  calc ∑ j, M.coeff (List.ofFn (Fin.init g)) (List.ofFn j) * M.u (g (Fin.last b)) (h (Fin.last a)) *
        algebraMap ℂ A (T j (Fin.init h))
      = (∑ j, M.coeff (List.ofFn (Fin.init g)) (List.ofFn j) * algebraMap ℂ A (T j (Fin.init h))) *
        M.u (g (Fin.last b)) (h (Fin.last a)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, mul_assoc, Algebra.commutes]
    _ = (∑ j, algebraMap ℂ A (T (Fin.init g) j) * M.coeff (List.ofFn j) (List.ofFn (Fin.init h))) *
        M.u (g (Fin.last b)) (h (Fin.last a)) := by rw [hgh]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc]

theorem tensorX_mem {ℓ ℓ' : Level} (h₁ : ℓ.1 = ℓ'.1) {T : HomMat N ℓ ℓ'}
    (hT : T ∈ M.homSpace ℓ ℓ') : tensorX ℓ ℓ' T ∈ M.homSpace ℓ.next ℓ'.next := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> cases h₁
  · exact ⟨M.extendRect_intertwines hT.1, fun _ => diagLast_extendRect T⟩
  · exact ⟨hT.1, fun h => absurd h (by simp [Level.next])⟩

end MagicUnitary

theorem tensorX_mul {ℓ ℓ' ℓ'' : Level} (h₁ : ℓ.1 = ℓ'.1) (h₂ : ℓ'.1 = ℓ''.1)
    (T : HomMat N ℓ' ℓ'') (S : HomMat N ℓ ℓ') :
    tensorX ℓ ℓ'' (T * S) = tensorX ℓ' ℓ'' T * tensorX ℓ ℓ' S := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> obtain ⟨_ | _, c⟩ := ℓ'' <;>
    cases h₁ <;> cases h₂
  · exact extendRect_mul T S
  · rfl

theorem tensorX_one (ℓ : Level) : tensorX ℓ ℓ (1 : HomMat N ℓ ℓ) = 1 := by
  obtain ⟨_ | _, a⟩ := ℓ
  · exact extendRect_one
  · rfl

theorem tensorX_conjTranspose {ℓ ℓ' : Level} (h₁ : ℓ.1 = ℓ'.1) (T : HomMat N ℓ ℓ') :
    tensorX ℓ' ℓ Tᴴ = (tensorX ℓ ℓ' T)ᴴ := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> cases h₁
  · exact extendRect_conjTranspose T
  · rfl

theorem tensorX_add {ℓ ℓ' : Level} (T S : HomMat N ℓ ℓ') :
    tensorX ℓ ℓ' (T + S) = tensorX ℓ ℓ' T + tensorX ℓ ℓ' S := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ'
  · exact extendRect_add T S
  · simp [tensorX]
  · simp [tensorX]
  · rfl

theorem tensorX_smul {ℓ ℓ' : Level} (c : ℂ) (T : HomMat N ℓ ℓ') :
    tensorX ℓ ℓ' (c • T) = c • tensorX ℓ ℓ' T := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ'
  · exact extendRect_smul c T
  · simp [tensorX]
  · simp [tensorX]
  · rfl

def coevEven (k : ℕ) : Matrix (Fin (k + 1) → Fin N) (Fin k → Fin N) ℂ :=
  Matrix.of fun g' g => if Fin.init g' = g then 1 else 0

def coevOdd (k : ℕ) : Matrix (Fin (k + 1) → Fin N) (Fin k → Fin N) ℂ :=
  Matrix.of fun g' g => if Fin.init g' = g ∧ some (g' (Fin.last k)) = lastLetter g then 1 else 0

def coev : (ℓ : Level) → HomMat N ℓ ℓ.next.next
  | (false, k) => coevEven k
  | (true, k) => coevOdd k

theorem extendRect_mul_coevEven {a b : ℕ} (x : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    extendRect x * coevEven a = coevEven b * x := by
  ext g' g
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_snoc]
  simp only [extendRect, coevEven, of_apply, Fin.snoc_last, Fin.init_snoc, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.init g') (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  rw [Finset.sum_eq_single (g' (Fin.last b)) (fun e _ he => Finset.sum_eq_zero fun j _ => by
    simp [Ne.symm he]) (by simp)]
  rw [Finset.sum_eq_single g (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem extendRect_mul_coevOdd {a b : ℕ} {x : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ}
    (hx : DiagLast x) : extendRect x * coevOdd a = coevOdd b * x := by
  ext g' g
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_snoc]
  simp only [extendRect, coevOdd, of_apply, Fin.snoc_last, Fin.init_snoc, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Fin.init g') (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  rw [Finset.sum_eq_single (g' (Fin.last b)) (fun e _ he => Finset.sum_eq_zero fun j _ => by
    simp [Ne.symm he]) (by simp)]
  rw [Finset.sum_eq_single g (fun j _ hj => by simp [hj]) (by simp)]
  by_cases h0 : x (Fin.init g') g = 0
  · simp [h0]
  · have hl := hx _ _ h0
    simp [hl]

namespace MagicUnitary

variable (M : MagicUnitary N A)

theorem coevEven_intertwines (k : ℕ) :
    M.unitaryMatrix (k + 1) * (coevEven k).map (algebraMap ℂ A) =
      (coevEven k).map (algebraMap ℂ A) * M.unitaryMatrix k := by
  ext g' g
  rw [← Fin.snoc_init_self g', Matrix.mul_apply, Matrix.mul_apply, sum_snoc]
  simp only [coevEven, unitaryMatrix, Matrix.map_apply, of_apply, Fin.init_snoc, M.coeff_snoc,
    apply_ite (algebraMap ℂ A), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (Fin.init g') (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, M.row, mul_one]

theorem coevOdd_intertwines (k : ℕ) :
    M.unitaryMatrix (k + 1) * (coevOdd k).map (algebraMap ℂ A) =
      (coevOdd k).map (algebraMap ℂ A) * M.unitaryMatrix k := by
  obtain _ | m := k
  · have h0 : coevOdd (N := N) 0 = 0 := by
      ext g' g
      simp [coevOdd, lastLetter]
    simp [h0]
  ext g' g
  rw [← Fin.snoc_init_self g', ← Fin.snoc_init_self g, Matrix.mul_apply, Matrix.mul_apply,
    sum_snoc, sum_snoc]
  simp only [coevOdd, unitaryMatrix, Matrix.map_apply, of_apply, Fin.init_snoc, Fin.snoc_last,
    lastLetter_succ, M.coeff_snoc, apply_ite (algebraMap ℂ A), map_one, map_zero, mul_ite,
    mul_one, mul_zero, ite_mul, one_mul, zero_mul, Option.some.injEq]
  have hL : ∀ F : (Fin (m + 1) → Fin N) → Fin N → A,
      (∑ x, ∑ x₁, if x₁ = Fin.snoc (Fin.init g) (g (Fin.last m)) ∧ x = g (Fin.last m) then F x₁ x
        else 0) = F g (g (Fin.last m)) := fun F => by
    rw [Finset.sum_eq_single (g (Fin.last m)) (fun x _ hx => Finset.sum_eq_zero fun x₁ _ => by
      simp [hx]) (by simp)]
    rw [Finset.sum_eq_single g (fun x₁ _ hx => by simp [Fin.snoc_init_self, hx]) (by simp)]
    simp [Fin.snoc_init_self]
  have hR : ∀ F : (Fin m → Fin N) → Fin N → A,
      (∑ x, ∑ x₁, if Fin.init g' = Fin.snoc x₁ x ∧ g' (Fin.last (m + 1)) = x then F x₁ x else 0) =
        if Fin.init g' (Fin.last m) = g' (Fin.last (m + 1)) then
          F (Fin.init (Fin.init g')) (g' (Fin.last (m + 1))) else 0 := fun F => by
    rw [Finset.sum_eq_single (g' (Fin.last (m + 1))) (fun x _ hx => Finset.sum_eq_zero fun x₁ _ => by
      simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single (Fin.init (Fin.init g')) (fun x₁ _ hx => by
      rw [ite_eq_right fun h => hx (by rw [h.1, Fin.init_snoc])]) (by simp)]
    by_cases hc : Fin.init g' (Fin.last m) = g' (Fin.last (m + 1))
    · rw [ite_eq_left ⟨by rw [← hc, Fin.snoc_init_self], rfl⟩, ite_eq_left hc]
    · rw [ite_eq_right fun h => hc (by rw [h.1, Fin.snoc_last]), ite_eq_right hc]
  rw [hL (fun x₁ x => M.coeff (List.ofFn (Fin.init g')) (List.ofFn x₁) * M.u (g' (Fin.last (m + 1))) x),
    hR (fun x₁ x => M.coeff (List.ofFn x₁) (List.ofFn (Fin.init g)) * M.u x (g (Fin.last m)))]
  have hsplit := M.coeff_snoc (Fin.init (Fin.init g')) (Fin.init g) (Fin.init g' (Fin.last m))
    (g (Fin.last m))
  rw [Fin.snoc_init_self, Fin.snoc_init_self] at hsplit
  rw [hsplit, mul_assoc]
  by_cases hc : Fin.init g' (Fin.last m) = g' (Fin.last (m + 1))
  · rw [ite_eq_left hc, hc, M.idem]
  · rw [ite_eq_right hc, M.col_orth _ hc, mul_zero]

theorem coev_mem (ℓ : Level) : coev ℓ ∈ M.homSpace ℓ ℓ.next.next := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact ⟨M.coevEven_intertwines k, fun h => absurd h (by simp)⟩
  · refine ⟨M.coevOdd_intertwines k, fun _ g' g hgg => ?_⟩
    have hgg' : (if Fin.init (g' : Fin (k + 1) → Fin N) = g ∧
        some ((g' : Fin (k + 1) → Fin N) (Fin.last k)) = lastLetter g then (1 : ℂ) else 0) ≠ 0 :=
      hgg
    split_ifs at hgg' with h
    · exact (lastLetter_succ (g' : Fin (k + 1) → Fin N)).trans h.2
    · exact absurd rfl hgg'

end MagicUnitary

theorem naturality {ℓ ℓ' : Level} (h₁ : ℓ.1 = ℓ'.1) {x : HomMat N ℓ ℓ'}
    (hx : ℓ.1 = true → DiagLast x) :
    tensorX ℓ.next ℓ'.next (tensorX ℓ ℓ' x) * coev ℓ = coev ℓ' * x := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> cases h₁
  · exact extendRect_mul_coevEven x
  · exact extendRect_mul_coevOdd (hx rfl)

theorem ne_snoc {k : ℕ} {j : Fin (k + 1) → Fin N} {g : Fin k → Fin N} {c : Fin N}
    (hj : j ≠ Fin.snoc g c) : ¬ (Fin.init j = g ∧ j (Fin.last k) = c) := fun h =>
  hj (by rw [← h.1, ← h.2, Fin.snoc_init_self])

theorem zigzag_odd_extend (k : ℕ) :
    (coevOdd (N := N) (k + 1))ᴴ * extendRect (coevEven (N := N) k) = 1 := by
  ext g' g
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.snoc g' (g' (Fin.last k))) fun j hj => by
    simp only [conjTranspose_apply, coevOdd, of_apply, lastLetter_succ, Option.some_inj]
    rw [ite_eq_right (ne_snoc hj), star_zero, zero_mul]]
  simp only [conjTranspose_apply, coevOdd, coevEven, extendRect, of_apply, Fin.init_snoc,
    Fin.snoc_last, lastLetter_succ, and_self, ite_true, star_one, one_mul, Matrix.one_apply]
  by_cases hl : g' (Fin.last k) = g (Fin.last k)
  · by_cases hi : Fin.init g' = Fin.init g
    · rw [ite_eq_left hl, ite_eq_left hi, ite_eq_left (by rw [← Fin.snoc_init_self g', ← Fin.snoc_init_self g, hi, hl])]
    · rw [ite_eq_left hl, ite_eq_right hi, ite_eq_right fun e => hi (by rw [e])]
  · rw [ite_eq_right hl, ite_eq_right fun e => hl (by rw [e])]

theorem zigzag_even_odd (m : ℕ) : (coevEven (N := N) (m + 1))ᴴ * coevOdd (N := N) (m + 1) = 1 := by
  ext g' g
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.snoc g (g (Fin.last m))) fun j hj => by
    simp only [coevOdd, of_apply, lastLetter_succ, Option.some_inj]
    rw [ite_eq_right (ne_snoc hj), mul_zero]]
  simp only [conjTranspose_apply, coevOdd, coevEven, of_apply, Fin.init_snoc, Fin.snoc_last,
    lastLetter_succ, and_self, ite_true, mul_one, Matrix.one_apply, apply_ite star, star_one,
    star_zero, eq_comm]

theorem zigzag_odd_even (k : ℕ) : (coevOdd (N := N) (k + 1))ᴴ * coevEven (N := N) (k + 1) = 1 := by
  ext g' g
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.snoc g' (g' (Fin.last k))) fun j hj => by
    simp only [conjTranspose_apply, coevOdd, of_apply, lastLetter_succ, Option.some_inj]
    rw [ite_eq_right (ne_snoc hj), star_zero, zero_mul]]
  simp only [conjTranspose_apply, coevOdd, coevEven, of_apply, Fin.init_snoc, Fin.snoc_last,
    lastLetter_succ, and_self, ite_true, star_one, one_mul, Matrix.one_apply]

theorem zigzag_extend_odd (k : ℕ) :
    extendRect (coevEven (N := N) k)ᴴ * coevOdd (N := N) (k + 1) = 1 := by
  ext g' g
  rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.snoc g (g (Fin.last k))) fun j hj => by
    simp only [coevOdd, of_apply, lastLetter_succ, Option.some_inj]
    rw [ite_eq_right (ne_snoc hj), mul_zero]]
  simp only [conjTranspose_apply, coevOdd, coevEven, extendRect, of_apply, Fin.init_snoc,
    Fin.snoc_last, lastLetter_succ, and_self, ite_true, mul_one, Matrix.one_apply,
    apply_ite star, star_one, star_zero]
  by_cases hl : g' (Fin.last k) = g (Fin.last k)
  · by_cases hi : Fin.init g = Fin.init g'
    · rw [ite_eq_left hl, ite_eq_left hi, ite_eq_left (by rw [← Fin.snoc_init_self g', ← Fin.snoc_init_self g, hi, hl])]
    · rw [ite_eq_left hl, ite_eq_right hi, ite_eq_right fun e => hi (by rw [e])]
  · rw [ite_eq_right hl, ite_eq_right fun e => hl (by rw [e])]

theorem next_next_fst (ℓ : Level) : ℓ.next.next.1 = ℓ.1 := by
  obtain ⟨_ | _, k⟩ := ℓ <;> rfl

theorem next_fst_ne (ℓ : Level) : ℓ.next.1 = !ℓ.1 := by
  obtain ⟨_ | _, k⟩ := ℓ <;> rfl

theorem zigzag_one {ℓ : Level} (hℓ : ℓ.1 = true → 0 < ℓ.2) :
    (coev (N := N) ℓ.next)ᴴ * tensorX ℓ ℓ.next.next (coev (N := N) ℓ) =
      (1 : HomMat N ℓ.next ℓ.next) := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact zigzag_odd_extend k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hℓ rfl; simp at this; omega⟩
    exact zigzag_even_odd m

theorem zigzag_two {ℓ : Level} (hℓ : ℓ.1 = true → 0 < ℓ.2) :
    tensorX ℓ.next.next ℓ (coev (N := N) ℓ)ᴴ * coev (N := N) ℓ.next =
      (1 : HomMat N ℓ.next ℓ.next) := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact zigzag_extend_odd k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hℓ rfl; simp at this; omega⟩
    exact zigzag_odd_even m

namespace MagicUnitary

variable (M : MagicUnitary N A)

def corner (ℓ ℓ' : Level) (q : HomMat N ℓ' ℓ') (p : HomMat N ℓ ℓ) : Submodule ℂ (HomMat N ℓ ℓ') where
  carrier := {x | x ∈ M.homSpace ℓ ℓ' ∧ q * x * p = x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by rw [Matrix.mul_smul, Matrix.smul_mul, hx.2]⟩

theorem finrank_corner_reciprocity {ℓ ℓ' : Level} (hℓ : ℓ.1 = true → 0 < ℓ.2)
    (hℓ' : ℓ'.1 = true → 0 < ℓ'.2) (h : ℓ.next.1 = ℓ'.1)
    {p : HomMat N ℓ ℓ} (hp : p ∈ M.homSpace ℓ ℓ) {q : HomMat N ℓ' ℓ'}
    (hq : q ∈ M.homSpace ℓ' ℓ') :
    Module.finrank ℂ (M.corner ℓ.next ℓ' q (tensorX ℓ ℓ p)) =
      Module.finrank ℂ (M.corner ℓ ℓ'.next (tensorX ℓ' ℓ' q) p) := by
  have h2 := next_next_fst ℓ
  have h3 := next_next_fst ℓ'
  have hpar : ℓ'.next.1 = ℓ.1 := by rw [next_fst_ne, ← h, next_fst_ne, Bool.not_not]
  let Φ : HomMat N ℓ.next ℓ' →ₗ[ℂ] HomMat N ℓ ℓ'.next :=
    { toFun x := tensorX ℓ.next ℓ' x * coev ℓ
      map_add' x y := by rw [tensorX_add, Matrix.add_mul]
      map_smul' c x := by rw [tensorX_smul, Matrix.smul_mul]; rfl }
  let Ψ : HomMat N ℓ ℓ'.next →ₗ[ℂ] HomMat N ℓ.next ℓ' :=
    { toFun y := (coev ℓ')ᴴ * tensorX ℓ ℓ'.next y
      map_add' x y := by rw [tensorX_add, Matrix.mul_add]
      map_smul' c x := by rw [tensorX_smul, Matrix.mul_smul]; rfl }
  have hΨΦ : ∀ x ∈ M.homSpace ℓ.next ℓ', Ψ (Φ x) = x := fun x hx => by
    show (coev ℓ')ᴴ * tensorX ℓ ℓ'.next (tensorX ℓ.next ℓ' x * coev ℓ) = x
    rw [tensorX_mul h2.symm (by rw [h2, hpar]), ← Matrix.mul_assoc]
    have hnat := naturality h.symm (x := xᴴ) ((M.conjTranspose_mem_homSpace h hx).2)
    have := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, ← tensorX_conjTranspose (hpar.trans h2.symm),
      ← tensorX_conjTranspose h.symm, conjTranspose_conjTranspose] at this
    rw [this, Matrix.mul_assoc, zigzag_one hℓ, Matrix.mul_one]
  have hΦΨ : ∀ y ∈ M.homSpace ℓ ℓ'.next, Φ (Ψ y) = y := fun y hy => by
    show tensorX ℓ.next ℓ' ((coev ℓ')ᴴ * tensorX ℓ ℓ'.next y) * coev ℓ = y
    rw [tensorX_mul (by rw [next_fst_ne, next_next_fst, ← hpar, next_fst_ne, Bool.not_not]) h3, Matrix.mul_assoc,
      naturality hpar.symm (fun h => hy.2 h), ← Matrix.mul_assoc, zigzag_two hℓ', Matrix.one_mul]
  have hΦmem : ∀ x ∈ M.corner ℓ.next ℓ' q (tensorX ℓ ℓ p),
      Φ x ∈ M.corner ℓ ℓ'.next (tensorX ℓ' ℓ' q) p := fun x hx => by
    refine ⟨M.mul_mem_homSpace h2.symm (M.tensorX_mem h hx.1) (M.coev_mem ℓ), ?_⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (tensorX ℓ.next ℓ' x),
      ← naturality rfl (fun h => hp.2 h), ← Matrix.mul_assoc (tensorX ℓ.next ℓ' x),
      ← Matrix.mul_assoc, ← tensorX_mul rfl h, ← tensorX_mul h rfl, ← Matrix.mul_assoc, hx.2]
  have hΨmem : ∀ y ∈ M.corner ℓ ℓ'.next (tensorX ℓ' ℓ' q) p,
      Ψ y ∈ M.corner ℓ.next ℓ' q (tensorX ℓ ℓ p) := fun y hy => by
    refine ⟨M.mul_mem_homSpace (by rw [next_fst_ne, next_next_fst, ← hpar, next_fst_ne, Bool.not_not])
      (M.conjTranspose_mem_homSpace h3.symm (M.coev_mem ℓ')) (M.tensorX_mem hpar.symm hy.1), ?_⟩
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    have hnat := naturality (ℓ := ℓ') rfl (x := qᴴ) ((M.conjTranspose_mem_homSpace rfl hq).2)
    have hq' := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, ← tensorX_conjTranspose rfl,
      ← tensorX_conjTranspose rfl, conjTranspose_conjTranspose] at hq'
    rw [← Matrix.mul_assoc q, ← hq', Matrix.mul_assoc (coev ℓ')ᴴ,
      Matrix.mul_assoc (coev ℓ')ᴴ, ← tensorX_mul hpar.symm rfl, ← tensorX_mul rfl hpar.symm, hy.2]
  let e : M.corner ℓ.next ℓ' q (tensorX ℓ ℓ p) ≃ₗ[ℂ]
      M.corner ℓ ℓ'.next (tensorX ℓ' ℓ' q) p :=
    { toFun x := ⟨Φ x.1, hΦmem x.1 x.2⟩
      invFun y := ⟨Ψ y.1, hΨmem y.1 y.2⟩
      map_add' x y := Subtype.ext (map_add Φ x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul Φ c x.1)
      left_inv x := Subtype.ext (hΨΦ x x.2.1)
      right_inv y := Subtype.ext (hΦΨ y y.2.1) }
  exact e.finrank_eq

end MagicUnitary

end MaxQSub.General
