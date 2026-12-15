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

theorem level_fst (r : ℕ) : (level r).1 = decide (r % 2 = 1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show level (r + 1) = (level r).next from rfl, next_fst_ne, ih]
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h, Nat.succ_mod_two_eq_one_iff]

theorem level_fst_eq_iff {a b : ℕ} : (level a).1 = (level b).1 ↔ a % 2 = b % 2 := by
  rw [level_fst, level_fst]
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [h, h']

theorem level_valid (r : ℕ) : (level r).1 = true → 0 < (level r).2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' r
  · simp [level_two_mul]
  · simp [level_two_mul_add_one]

theorem sum_cons {E : Type*} [AddCommMonoid E] {k : ℕ} (f : (Fin (k + 1) → Fin N) → E) :
    ∑ j, f j = ∑ a : Fin N, ∑ j : Fin k → Fin N, f (Fin.cons a j) := by
  rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type]
  rfl

def consMat {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    Matrix (Fin (b + 1) → Fin N) (Fin (a + 1) → Fin N) ℂ :=
  Matrix.of fun g h => if g 0 = h 0 then T (Fin.tail g) (Fin.tail h) else 0

theorem consMat_cons {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) (c d : Fin N)
    (g : Fin b → Fin N) (h : Fin a → Fin N) :
    consMat T (Fin.cons c g) (Fin.cons d h) = if c = d then T g h else 0 := by
  simp [consMat]

theorem consMat_mul {a b c : ℕ} (T : Matrix (Fin c → Fin N) (Fin b → Fin N) ℂ)
    (S : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    consMat (T * S) = consMat T * consMat S := by
  ext g h
  rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h, consMat_cons]
  simp only [Matrix.mul_apply]
  rw [sum_cons]
  simp only [consMat_cons, ite_mul, zero_mul, mul_ite, mul_zero]
  by_cases hl : g 0 = h 0
  · rw [ite_eq_left hl, Finset.sum_eq_single (g 0) (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp [hl]
  · rw [ite_eq_right hl]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs with h1 h2
    · exact absurd (h2.trans h1) hl
    · rfl
    · rfl

theorem consMat_one {k : ℕ} : consMat (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) = 1 := by
  ext g h
  rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h, consMat_cons]
  by_cases h0 : g 0 = h 0
  · by_cases ht : Fin.tail g = Fin.tail h
    · rw [ite_eq_left h0, ht, h0, Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [ite_eq_left h0, Matrix.one_apply_ne ht, Matrix.one_apply_ne fun e => ht (Fin.cons_inj.1 e).2]
  · rw [ite_eq_right h0, Matrix.one_apply_ne fun e => h0 (Fin.cons_inj.1 e).1]

theorem consMat_conjTranspose {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    consMat Tᴴ = (consMat T)ᴴ := by
  ext g h
  rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h, conjTranspose_apply, consMat_cons,
    consMat_cons, conjTranspose_apply]
  by_cases hl : g 0 = h 0
  · rw [ite_eq_left hl, ite_eq_left hl.symm]
  · rw [ite_eq_right hl, ite_eq_right fun e => hl e.symm, star_zero]

theorem consMat_add {a b : ℕ} (T S : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    consMat (T + S) = consMat T + consMat S := by
  ext g h
  simp only [consMat, of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem consMat_smul {a b : ℕ} (c : ℂ) (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    consMat (c • T) = c • consMat T := by
  ext g h
  simp only [consMat, of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem consMat_extendRect {a b : ℕ} (T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) :
    consMat (extendRect T) = extendRect (consMat T) := by
  ext g h
  simp only [consMat, extendRect, of_apply, Fin.tail_init_eq_init_tail]
  have hg : Fin.tail g (Fin.last b) = g (Fin.last (b + 1)) := by simp [Fin.tail]
  have hh : Fin.tail h (Fin.last a) = h (Fin.last (a + 1)) := by simp [Fin.tail]
  rw [hg, hh, show Fin.init g 0 = g 0 from rfl, show Fin.init h 0 = h 0 from rfl]
  split_ifs <;> simp_all

theorem eq_iff_head_tail {k : ℕ} {x y : Fin (k + 1) → Fin N} :
    x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h.1, h.2]⟩

theorem init_eq_iff {k : ℕ} {g' : Fin (k + 2) → Fin N} {g : Fin (k + 1) → Fin N} :
    Fin.init g' = g ↔ g' 0 = g 0 ∧ Fin.init (Fin.tail g') = Fin.tail g := by
  rw [eq_iff_head_tail, Fin.tail_init_eq_init_tail]
  rfl

theorem consMat_coevEven (k : ℕ) : consMat (coevEven (N := N) k) = coevEven (k + 1) := by
  ext g' g
  simp only [consMat, coevEven, of_apply]
  by_cases h1 : g' 0 = g 0 <;> by_cases h2 : Fin.init (Fin.tail g') = Fin.tail g <;>
    simp [h1, h2, init_eq_iff]

theorem consMat_coevOdd (m : ℕ) : consMat (coevOdd (N := N) (m + 1)) = coevOdd (m + 2) := by
  ext g' g
  simp only [consMat, coevOdd, of_apply, lastLetter_succ, Option.some.injEq]
  have e1 : Fin.tail g' (Fin.last (m + 1)) = g' (Fin.last (m + 2)) := by simp [Fin.tail]
  have e2 : Fin.tail g (Fin.last m) = g (Fin.last (m + 1)) := by simp [Fin.tail]
  rw [e1, e2]
  by_cases h1 : g' 0 = g 0 <;> by_cases h2 : Fin.init (Fin.tail g') = Fin.tail g <;>
    simp [h1, h2, init_eq_iff]

theorem diagLast_consMat {a b : ℕ} {T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ}
    (hT : DiagLast T) : DiagLast (consMat T) := fun g h hgh => by
  simp only [consMat, of_apply] at hgh
  by_cases h0 : g 0 = h 0
  swap
  · exact absurd (ite_eq_right h0) hgh
  rw [ite_eq_left h0] at hgh
  have key := hT _ _ hgh
  obtain _ | m := b <;> obtain _ | m' := a
  · simp [lastLetter_succ, h0]
  · simp [lastLetter] at key
  · simp [lastLetter] at key
  · rw [lastLetter_succ, lastLetter_succ] at key ⊢
    simpa [Fin.tail] using key

def leftX : (ℓ ℓ' : Level) → HomMat N ℓ ℓ' → HomMat N ℓ.next.next ℓ'.next.next
  | (false, _), (false, _), T => consMat T
  | (false, _), (true, _), T => consMat T
  | (true, _), (false, _), T => consMat T
  | (true, _), (true, _), T => consMat T

theorem leftX_mul {ℓ ℓ' ℓ'' : Level} (T : HomMat N ℓ' ℓ'') (S : HomMat N ℓ ℓ') :
    leftX ℓ ℓ'' (T * S) = leftX ℓ' ℓ'' T * leftX ℓ ℓ' S := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> obtain ⟨_ | _, c⟩ := ℓ'' <;>
    exact consMat_mul T S

theorem leftX_one (ℓ : Level) : leftX ℓ ℓ (1 : HomMat N ℓ ℓ) = 1 := by
  obtain ⟨_ | _, a⟩ := ℓ <;> exact consMat_one

theorem leftX_conjTranspose {ℓ ℓ' : Level} (T : HomMat N ℓ ℓ') :
    leftX ℓ' ℓ Tᴴ = (leftX ℓ ℓ' T)ᴴ := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> exact consMat_conjTranspose T

theorem leftX_add {ℓ ℓ' : Level} (T S : HomMat N ℓ ℓ') :
    leftX ℓ ℓ' (T + S) = leftX ℓ ℓ' T + leftX ℓ ℓ' S := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> exact consMat_add T S

theorem leftX_smul {ℓ ℓ' : Level} (c : ℂ) (T : HomMat N ℓ ℓ') :
    leftX ℓ ℓ' (c • T) = c • leftX ℓ ℓ' T := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> exact consMat_smul c T

theorem leftX_tensorX {ℓ ℓ' : Level} (h : ℓ.1 = ℓ'.1) (T : HomMat N ℓ ℓ') :
    leftX ℓ.next ℓ'.next (tensorX ℓ ℓ' T) = tensorX ℓ.next.next ℓ'.next.next (leftX ℓ ℓ' T) := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> cases h
  · exact consMat_extendRect T
  · rfl

theorem leftX_coev {ℓ : Level} (hℓ : ℓ.1 = true → 0 < ℓ.2) :
    leftX ℓ ℓ.next.next (coev ℓ) = coev (N := N) ℓ.next.next := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact consMat_coevEven k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hℓ rfl; simp at this; omega⟩
    exact consMat_coevOdd m

theorem diagLast_leftX {ℓ ℓ' : Level} {T : HomMat N ℓ ℓ'} (hT : DiagLast T) :
    DiagLast (leftX ℓ ℓ' T) := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ' <;> exact diagLast_consMat hT

namespace MagicUnitary

variable (M : MagicUnitary N A)

theorem coeff_cons_ofFn {k : ℕ} (c d : Fin N) (g h : Fin k → Fin N) :
    M.coeff (List.ofFn (Fin.cons c g : Fin (k + 1) → Fin N))
      (List.ofFn (Fin.cons d h : Fin (k + 1) → Fin N)) =
      M.u c d * M.coeff (List.ofFn g) (List.ofFn h) := by
  simp [List.ofFn_succ, coeff]

theorem consMat_intertwines {a b : ℕ} {T : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ}
    (hT : M.unitaryMatrix b * T.map (algebraMap ℂ A) = T.map (algebraMap ℂ A) * M.unitaryMatrix a) :
    M.unitaryMatrix (b + 1) * (consMat T).map (algebraMap ℂ A) =
      (consMat T).map (algebraMap ℂ A) * M.unitaryMatrix (a + 1) := by
  ext g h
  rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h]
  have hgh := congrFun (congrFun hT (Fin.tail g)) (Fin.tail h)
  simp only [Matrix.mul_apply, Matrix.map_apply, unitaryMatrix, of_apply] at hgh ⊢
  rw [sum_cons, sum_cons]
  simp only [consMat_cons, M.coeff_cons_ofFn, apply_ite (algebraMap ℂ A), map_zero, mul_ite,
    mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (h 0) (fun x _ hx => Finset.sum_eq_zero fun j _ => by simp [hx])
      (by simp),
    Finset.sum_eq_single (g 0) (fun x _ hx => Finset.sum_eq_zero fun j _ => by simp [Ne.symm hx])
      (by simp)]
  simp only [ite_true]
  calc ∑ j, M.u (g 0) (h 0) * M.coeff (List.ofFn (Fin.tail g)) (List.ofFn j) *
        algebraMap ℂ A (T j (Fin.tail h))
      = M.u (g 0) (h 0) * ∑ j, M.coeff (List.ofFn (Fin.tail g)) (List.ofFn j) *
        algebraMap ℂ A (T j (Fin.tail h)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = M.u (g 0) (h 0) * ∑ j, algebraMap ℂ A (T (Fin.tail g) j) *
        M.coeff (List.ofFn j) (List.ofFn (Fin.tail h)) := by rw [hgh]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← mul_assoc, Algebra.commutes]

theorem leftX_mem {ℓ ℓ' : Level} {T : HomMat N ℓ ℓ'} (hT : T ∈ M.homSpace ℓ ℓ') :
    leftX ℓ ℓ' T ∈ M.homSpace ℓ.next.next ℓ'.next.next := by
  obtain ⟨_ | _, a⟩ := ℓ <;> obtain ⟨_ | _, b⟩ := ℓ'
  · exact ⟨M.consMat_intertwines hT.1, fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨M.consMat_intertwines hT.1, fun h => absurd h Bool.false_ne_true⟩
  · exact ⟨M.consMat_intertwines hT.1, fun _ => diagLast_consMat (hT.2 rfl)⟩
  · exact ⟨M.consMat_intertwines hT.1, fun _ => diagLast_consMat (hT.2 rfl)⟩

end MagicUnitary

def addStrand (a b : ℕ) (x : HomMat N (level a) (level b)) :
    HomMat N (level (a + 1)) (level (b + 1)) :=
  tensorX (level a) (level b) x

def cup (a : ℕ) : HomMat N (level a) (level (a + 2)) := coev (level a)

def addLetter (a b : ℕ) (x : HomMat N (level a) (level b)) :
    HomMat N (level (a + 2)) (level (b + 2)) :=
  leftX (level a) (level b) x

theorem addStrand_mul {a b c : ℕ} (h₁ : (level a).1 = (level b).1) (h₂ : (level b).1 = (level c).1)
    (x : HomMat N (level b) (level c)) (y : HomMat N (level a) (level b)) :
    addStrand a c (x * y) = addStrand b c x * addStrand a b y :=
  tensorX_mul h₁ h₂ x y

theorem addStrand_one (a : ℕ) : addStrand a a (1 : HomMat N (level a) (level a)) = 1 :=
  tensorX_one _

theorem addStrand_conjTranspose {a b : ℕ} (h : (level a).1 = (level b).1)
    (x : HomMat N (level a) (level b)) : addStrand b a xᴴ = (addStrand a b x)ᴴ :=
  tensorX_conjTranspose h x

theorem addStrand_add {a b : ℕ} (x y : HomMat N (level a) (level b)) :
    addStrand a b (x + y) = addStrand a b x + addStrand a b y :=
  tensorX_add x y

theorem addStrand_smul {a b : ℕ} (c : ℂ) (x : HomMat N (level a) (level b)) :
    addStrand a b (c • x) = c • addStrand a b x :=
  tensorX_smul c x

theorem addStrand_zero (a b : ℕ) : addStrand a b (0 : HomMat N (level a) (level b)) = 0 := by
  have := addStrand_smul (0 : ℂ) (0 : HomMat N (level a) (level b))
  rwa [zero_smul, zero_smul] at this

theorem addStrand_sum {a b : ℕ} {ι : Type*} (P : Finset ι) (f : ι → HomMat N (level a) (level b)) :
    addStrand a b (∑ i ∈ P, f i) = ∑ i ∈ P, addStrand a b (f i) :=
  map_sum (AddMonoidHom.mk' (addStrand a b) addStrand_add) f P

def strands (s : ℕ) : (r : ℕ) → HomMat N (level s) (level s) → HomMat N (level (s + r)) (level (s + r))
  | 0, x => x
  | r + 1, x => addStrand (s + r) (s + r) (strands s r x)

theorem naturality_cup {a b : ℕ} (h : (level a).1 = (level b).1) {x : HomMat N (level a) (level b)}
    (hx : (level a).1 = true → DiagLast x) :
    addStrand (a + 1) (b + 1) (addStrand a b x) * cup a = cup b * x :=
  naturality h hx

theorem cup_zigzag_one (a : ℕ) : (cup (N := N) (a + 1))ᴴ * addStrand a (a + 2) (cup a) =
    (1 : HomMat N (level (a + 1)) (level (a + 1))) :=
  zigzag_one (level_valid a)

theorem cup_zigzag_two (a : ℕ) : addStrand (a + 2) a (cup (N := N) a)ᴴ * cup (a + 1) =
    (1 : HomMat N (level (a + 1)) (level (a + 1))) :=
  zigzag_two (level_valid a)

theorem addLetter_mul {a b c : ℕ} (x : HomMat N (level b) (level c)) (y : HomMat N (level a) (level b)) :
    addLetter a c (x * y) = addLetter b c x * addLetter a b y :=
  leftX_mul x y

theorem addLetter_conjTranspose {a b : ℕ} (x : HomMat N (level a) (level b)) :
    addLetter b a xᴴ = (addLetter a b x)ᴴ :=
  leftX_conjTranspose x

theorem addLetter_addStrand {a b : ℕ} (h : (level a).1 = (level b).1)
    (x : HomMat N (level a) (level b)) :
    addLetter (a + 1) (b + 1) (addStrand a b x) = addStrand (a + 2) (b + 2) (addLetter a b x) :=
  leftX_tensorX h x

theorem addLetter_cup (a : ℕ) : addLetter a (a + 2) (cup (N := N) a) = cup (a + 2) :=
  leftX_coev (level_valid a)

theorem addLetter_one (a : ℕ) : addLetter a a (1 : HomMat N (level a) (level a)) = 1 :=
  leftX_one _

theorem addLetter_add {a b : ℕ} (x y : HomMat N (level a) (level b)) :
    addLetter a b (x + y) = addLetter a b x + addLetter a b y :=
  leftX_add x y

theorem addLetter_smul {a b : ℕ} (c : ℂ) (x : HomMat N (level a) (level b)) :
    addLetter a b (c • x) = c • addLetter a b x :=
  leftX_smul c x

theorem coevEven_conjTranspose_mul (k : ℕ) :
    (coevEven (N := N) k)ᴴ * coevEven k = (N : ℂ) • (1 : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) := by
  ext g h
  rw [Matrix.mul_apply, sum_snoc]
  simp only [coevEven, conjTranspose_apply, of_apply, Fin.init_snoc, Matrix.smul_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  by_cases hgh : g = h
  · subst hgh
    simp
  · simp [hgh]

theorem coevOdd_conjTranspose_mul (m : ℕ) :
    (coevOdd (N := N) (m + 1))ᴴ * coevOdd (N := N) (m + 1) =
      (1 : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ) := by
  ext g h
  rw [Matrix.mul_apply, sum_snoc]
  simp only [coevOdd, conjTranspose_apply, of_apply, Fin.init_snoc, Fin.snoc_last, lastLetter_succ,
    Option.some.injEq, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul,
    zero_mul]
  by_cases hgh : g = h
  · subst hgh
    simp [Finset.sum_ite_eq', ite_and]
  · simp only [ite_and]
    rw [ite_eq_right hgh]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = g
    · subst hj
      simp [hgh]
    · simp [hj]

theorem coev_conjTranspose_mul_coev (ℓ : Level) (hℓ : ℓ.1 = true → 0 < ℓ.2) :
    (coev (N := N) ℓ)ᴴ * coev ℓ = (if ℓ.1 then (1 : ℂ) else N) • (1 : HomMat N ℓ ℓ) := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact coevEven_conjTranspose_mul k
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hℓ rfl; simp at this; omega⟩
    rw [ite_eq_left rfl, one_smul]
    exact coevOdd_conjTranspose_mul m

theorem cup_conjTranspose_mul_cup (a : ℕ) :
    (cup (N := N) a)ᴴ * cup a = (if (level a).1 then (1 : ℂ) else N) • (1 : HomMat N (level a) (level a)) :=
  coev_conjTranspose_mul_coev (level a) (level_valid a)

theorem cupScalar_ne_zero (hN : 0 < N) (a : ℕ) : (if (level a).1 then (1 : ℂ) else N) ≠ 0 := by
  split_ifs
  · exact one_ne_zero
  · exact Nat.cast_ne_zero.2 hN.ne'

theorem naturality_cup_star {a b : ℕ} (h : (level a).1 = (level b).1)
    {x : HomMat N (level a) (level b)} (hx : (level b).1 = true → DiagLast xᴴ) :
    (cup b)ᴴ * addStrand (a + 1) (b + 1) (addStrand a b x) = x * (cup a)ᴴ := by
  have hnat := congrArg conjTranspose (naturality_cup h.symm (x := xᴴ) hx)
  have h' : (level (b + 1)).1 = (level (a + 1)).1 := by
    rw [show level (b + 1) = (level b).next from rfl, show level (a + 1) = (level a).next from rfl,
      next_fst_ne, next_fst_ne, h]
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    ← addStrand_conjTranspose h' (addStrand b a xᴴ), ← addStrand_conjTranspose h.symm xᴴ,
    conjTranspose_conjTranspose] at hnat

def ent {m n : ℕ} (X : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ) (I J : Word N) : ℂ :=
  if h : I.length = m ∧ J.length = n then
    X (fun i => I[i.1]'(by rw [h.1]; exact i.2)) (fun j => J[j.1]'(by rw [h.2]; exact j.2))
  else 0

theorem ent_eq_zero {m n : ℕ} (X : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ) {I J : Word N}
    (h : ¬ (I.length = m ∧ J.length = n)) : ent X I J = 0 := by
  simp only [ent, h, dite_false]

theorem ent_ofFn {m n : ℕ} (X : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ) (g : Fin m → Fin N)
    (h : Fin n → Fin N) : ent X (List.ofFn g) (List.ofFn h) = X g h := by
  simp [ent]

theorem ext_ent {m n : ℕ} {X Y : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ}
    (h : ∀ I J, ent X I J = ent Y I J) : X = Y :=
  Matrix.ext fun g g' => by rw [← ent_ofFn X g g', ← ent_ofFn Y g g', h]

theorem ent_mul {m n k : ℕ} (X : Matrix (Fin m → Fin N) (Fin n → Fin N) ℂ)
    (Y : Matrix (Fin n → Fin N) (Fin k → Fin N) ℂ) (I K : Word N) :
    ent (X * Y) I K = ∑ J ∈ words N n, ent X I J * ent Y J K := by
  by_cases h : I.length = m ∧ K.length = k
  · obtain ⟨g, rfl⟩ := exists_ofFn h.1
    obtain ⟨g', rfl⟩ := exists_ofFn h.2
    rw [ent_ofFn, Matrix.mul_apply, sum_words_eq_sum_ofFn]
    simp only [ent_ofFn]
  · rw [ent_eq_zero _ h]
    refine (Finset.sum_eq_zero fun J _ => ?_).symm
    rcases not_and_or.1 h with h1 | h1
    · rw [ent_eq_zero X fun h' => h1 h'.1, zero_mul]
    · rw [ent_eq_zero Y fun h' => h1 h'.2, mul_zero]

theorem cons_ofFn {k : ℕ} (c : Fin N) (g : Fin k → Fin N) :
    c :: List.ofFn g = List.ofFn (Fin.cons c g : Fin (k + 1) → Fin N) := by
  simp [List.ofFn_succ]

theorem append_ofFn {k : ℕ} (c : Fin N) (g : Fin k → Fin N) :
    List.ofFn g ++ [c] = List.ofFn (Fin.snoc g c : Fin (k + 1) → Fin N) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem ent_consMat {a b : ℕ} (X : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) (c d : Fin N)
    (I J : Word N) : ent (consMat X) (c :: I) (d :: J) = if c = d then ent X I J else 0 := by
  by_cases h : I.length = b ∧ J.length = a
  · obtain ⟨g, rfl⟩ := exists_ofFn h.1
    obtain ⟨g', rfl⟩ := exists_ofFn h.2
    rw [cons_ofFn, cons_ofFn, ent_ofFn, consMat_cons, ent_ofFn]
  · rw [ent_eq_zero _ (by simpa using h), ent_eq_zero _ h, ite_self]

theorem ent_extendRect {a b : ℕ} (X : Matrix (Fin b → Fin N) (Fin a → Fin N) ℂ) (c d : Fin N)
    (I J : Word N) : ent (extendRect X) (I ++ [c]) (J ++ [d]) = if c = d then ent X I J else 0 := by
  by_cases h : I.length = b ∧ J.length = a
  · obtain ⟨g, rfl⟩ := exists_ofFn h.1
    obtain ⟨g', rfl⟩ := exists_ofFn h.2
    rw [append_ofFn, append_ofFn, ent_ofFn, ent_ofFn]
    simp [extendRect]
  · rw [ent_eq_zero _ (by simpa using h), ent_eq_zero _ h, ite_self]

theorem ent_leftX (ℓ ℓ' : Level) (X : HomMat N ℓ ℓ') : ent (leftX ℓ ℓ' X) = ent (consMat X) := by
  obtain ⟨_ | _, k⟩ := ℓ <;> obtain ⟨_ | _, l⟩ := ℓ' <;> rfl

theorem ent_tensorX_even (ℓ : Level) (h : ℓ.1 = false) (X : HomMat N ℓ ℓ) :
    ent (tensorX ℓ ℓ X) = ent (extendRect X) := by
  obtain ⟨_ | _, k⟩ := ℓ
  · rfl
  · exact absurd h (by simp)

theorem ent_tensorX_odd (ℓ : Level) (h : ℓ.1 = true) (X : HomMat N ℓ ℓ) :
    ent (tensorX ℓ ℓ X) = ent X := by
  obtain ⟨_ | _, k⟩ := ℓ
  · exact absurd h (by simp)
  · rfl

def letterLin (a b : ℕ) :
    HomMat N (level a) (level b) →ₗ[ℂ] HomMat N (level (a + 2)) (level (b + 2)) where
  toFun := addLetter a b
  map_add' := addLetter_add
  map_smul' := addLetter_smul

def padL (t : ℕ) :
    (k : ℕ) → HomMat N (level 0) (level (2 * t)) →ₗ[ℂ] HomMat N (level (2 * k)) (level (2 * t + 2 * k))
  | 0 => LinearMap.id
  | k + 1 => letterLin (2 * k) (2 * t + 2 * k) ∘ₗ padL t k

def castL {a m m' : ℕ} (h : m = m') :
    HomMat N (level a) (level m) →ₗ[ℂ] HomMat N (level a) (level m') :=
  h ▸ LinearMap.id

theorem ent_castL {a m m' : ℕ} (h : m = m') (X : HomMat N (level a) (level m)) :
    ent (castL h X) = ent X := by
  subst h
  rfl

variable (N) in
structure Category where
  hom : (a b : ℕ) → Submodule ℂ (HomMat N (level a) (level b))
  diagLast : ∀ {a b : ℕ} {x : HomMat N (level a) (level b)}, x ∈ hom a b →
    (level a).1 = true → DiagLast x
  mul_mem : ∀ {a b c : ℕ} {x : HomMat N (level b) (level c)} {y : HomMat N (level a) (level b)},
    (level a).1 = (level b).1 → x ∈ hom b c → y ∈ hom a b → x * y ∈ hom a c
  conjTranspose_mem : ∀ {a b : ℕ} {x : HomMat N (level a) (level b)},
    (level a).1 = (level b).1 → x ∈ hom a b → xᴴ ∈ hom b a
  one_mem : ∀ a, (1 : HomMat N (level a) (level a)) ∈ hom a a
  addStrand_mem : ∀ {a b : ℕ} {x : HomMat N (level a) (level b)},
    (level a).1 = (level b).1 → x ∈ hom a b → addStrand a b x ∈ hom (a + 1) (b + 1)
  cup_mem : ∀ a, cup a ∈ hom a (a + 2)
  addLetter_mem : ∀ {a b : ℕ} {x : HomMat N (level a) (level b)},
    x ∈ hom a b → addLetter a b x ∈ hom (a + 2) (b + 2)

namespace MagicUnitary

variable (M : MagicUnitary N A)

def category : Category N where
  hom a b := M.homSpace (level a) (level b)
  diagLast hx h := hx.2 h
  mul_mem h hx hy := M.mul_mem_homSpace h hx hy
  conjTranspose_mem h hx := M.conjTranspose_mem_homSpace h hx
  one_mem a := M.one_mem_homSpace (level a)
  addStrand_mem h hx := M.tensorX_mem h hx
  cup_mem a := M.coev_mem (level a)
  addLetter_mem hx := M.leftX_mem hx

end MagicUnitary

namespace Category

variable (C : Category N)

def corner (a b : ℕ) (q : HomMat N (level b) (level b)) (p : HomMat N (level a) (level a)) :
    Submodule ℂ (HomMat N (level a) (level b)) where
  carrier := {x | x ∈ C.hom a b ∧ q * x * p = x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, by rw [Matrix.mul_add, Matrix.add_mul, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨Submodule.smul_mem _ c hx.1, by rw [Matrix.mul_smul, Matrix.smul_mul, hx.2]⟩

theorem finrank_corner_reciprocity {a b : ℕ} (h : (level (a + 1)).1 = (level b).1)
    {p : HomMat N (level a) (level a)} (hp : p ∈ C.hom a a) {q : HomMat N (level b) (level b)}
    (hq : q ∈ C.hom b b) :
    Module.finrank ℂ (C.corner (a + 1) b q (addStrand a a p)) =
      Module.finrank ℂ (C.corner a (b + 1) (addStrand b b q) p) := by
  have h2 : (level a).1 = (level (a + 2)).1 := (next_next_fst (level a)).symm
  have h3 : (level b).1 = (level (b + 2)).1 := (next_next_fst (level b)).symm
  have hpar : (level (b + 1)).1 = (level a).1 := by
    rw [level_fst_eq_iff] at h ⊢
    omega
  have hab : (level (a + 1)).1 = (level (b + 2)).1 := by
    rw [level_fst_eq_iff] at h ⊢
    omega
  have ha2 : (level (a + 2)).1 = (level (b + 1)).1 := by
    rw [level_fst_eq_iff] at h ⊢
    omega
  let Φ : HomMat N (level (a + 1)) (level b) →ₗ[ℂ] HomMat N (level a) (level (b + 1)) :=
    { toFun x := addStrand (a + 1) b x * cup a
      map_add' x y := by rw [addStrand_add, Matrix.add_mul]
      map_smul' c x := by rw [addStrand_smul, Matrix.smul_mul]; rfl }
  let Ψ : HomMat N (level a) (level (b + 1)) →ₗ[ℂ] HomMat N (level (a + 1)) (level b) :=
    { toFun y := (cup b)ᴴ * addStrand a (b + 1) y
      map_add' x y := by rw [addStrand_add, Matrix.mul_add]
      map_smul' c x := by rw [addStrand_smul, Matrix.mul_smul]; rfl }
  have hΨΦ : ∀ x ∈ C.hom (a + 1) b, Ψ (Φ x) = x := fun x hx => by
    show (cup b)ᴴ * addStrand a (b + 1) (addStrand (a + 1) b x * cup a) = x
    rw [addStrand_mul h2 ha2, ← Matrix.mul_assoc]
    have hnat := naturality_cup h.symm (x := xᴴ) (C.diagLast (C.conjTranspose_mem h hx))
    have := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, ← addStrand_conjTranspose ha2.symm,
      ← addStrand_conjTranspose h.symm, conjTranspose_conjTranspose] at this
    rw [this, Matrix.mul_assoc, cup_zigzag_one, Matrix.mul_one]
  have hΦΨ : ∀ y ∈ C.hom a (b + 1), Φ (Ψ y) = y := fun y hy => by
    show addStrand (a + 1) b ((cup b)ᴴ * addStrand a (b + 1) y) * cup a = y
    rw [addStrand_mul hab h3.symm, Matrix.mul_assoc,
      naturality_cup hpar.symm (fun h => C.diagLast hy h), ← Matrix.mul_assoc, cup_zigzag_two,
      Matrix.one_mul]
  have hΦmem : ∀ x ∈ C.corner (a + 1) b q (addStrand a a p),
      Φ x ∈ C.corner a (b + 1) (addStrand b b q) p := fun x hx => by
    refine ⟨C.mul_mem h2 (C.addStrand_mem h hx.1) (C.cup_mem a), ?_⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mul_assoc, Matrix.mul_assoc (addStrand (a + 1) b x),
      ← naturality_cup rfl (fun h => C.diagLast hp h), ← Matrix.mul_assoc (addStrand (a + 1) b x),
      ← Matrix.mul_assoc, ← addStrand_mul rfl h, ← addStrand_mul h rfl, ← Matrix.mul_assoc, hx.2]
  have hΨmem : ∀ y ∈ C.corner a (b + 1) (addStrand b b q) p,
      Ψ y ∈ C.corner (a + 1) b q (addStrand a a p) := fun y hy => by
    refine ⟨C.mul_mem hab (C.conjTranspose_mem h3 (C.cup_mem b)) (C.addStrand_mem hpar.symm hy.1), ?_⟩
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    have hnat := naturality_cup (a := b) rfl (x := qᴴ) (C.diagLast (C.conjTranspose_mem rfl hq))
    have hq' := congrArg conjTranspose hnat
    rw [conjTranspose_mul, conjTranspose_mul, ← addStrand_conjTranspose rfl,
      ← addStrand_conjTranspose rfl, conjTranspose_conjTranspose] at hq'
    rw [← Matrix.mul_assoc q, ← hq', Matrix.mul_assoc (cup b)ᴴ, Matrix.mul_assoc (cup b)ᴴ,
      ← addStrand_mul hpar.symm rfl, ← addStrand_mul rfl hpar.symm, hy.2]
  let e : C.corner (a + 1) b q (addStrand a a p) ≃ₗ[ℂ] C.corner a (b + 1) (addStrand b b q) p :=
    { toFun x := ⟨Φ x.1, hΦmem x.1 x.2⟩
      invFun y := ⟨Ψ y.1, hΨmem y.1 y.2⟩
      map_add' x y := Subtype.ext (map_add Φ x.1 y.1)
      map_smul' c x := Subtype.ext (map_smul Φ c x.1)
      left_inv x := Subtype.ext (hΨΦ x x.2.1)
      right_inv y := Subtype.ext (hΦΨ y y.2.1) }
  exact e.finrank_eq

end Category

end MaxQSub.General
