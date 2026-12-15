import MaxQSub.General.Assembly
import MaxQSub.General.Average
import MaxQSub.General.Cited
import MaxQSub.General.Seven
import MaxQSub.General.Finite
import MaxQSub.General.Graph
import MaxQSub.General.Spectral
import MaxQSub.General.LevelSix
import MaxQSub.Main

namespace MaxQSub.General

variable {N : ℕ} {A : Type} [CStarAlgebra A]

theorem not_comparison_transposition (hN : 8 ≤ N) {k : ℕ} (hk : 7 ≤ k) :
    ¬ Comparison N (N - 2) (upperBound N (N - 2)) k :=
  not_comparison_of_eight_le (by exact_mod_cast hN) hk

namespace MagicUnitary

variable (M : MagicUnitary N A)

theorem comparison_of_isFirstDifference (hN : 6 ≤ N) {k : ℕ} (hk : 7 ≤ k) {z : Word N → ℂ}
    (hz : M.IsFirstDifference k z) {x : ℝ} (φ : M.SpectralState x) {U : ℕ → ℝ}
    (hU : φ.HasListBound U) : Comparison N x U k := by
  obtain ⟨w, hw, hunit⟩ := hz.exists_isExotic
  exact comparison_of_isExotic (by omega) hk hw hunit hz.isFreeBelow φ hU

theorem exists_spectralState_six (M : MagicUnitary 6 A) (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    {k : ℕ} (hk : 7 ≤ k) {z : Word 6 → ℂ} (hz : M.IsFirstDifference k z) :
    ∃ x : ℝ, 23 / 5 ≤ x ∧ x < 6 ∧ Nonempty (M.SpectralState x) := by
  obtain ⟨φ⟩ := M.woronowicz_1987_theorem_4_2_haarState hΔ hS
  rcases φ.trichotomy (x₀ := 23 / 5) (by norm_num) (by norm_num) with hx | ⟨x₁, -, hx₁, hm⟩ | hε
  · exact_mod_cast hx
  · refine absurd (fun r => ?_) (M.not_moments_le_six hΔ hS hk hz hx₁)
    simpa [φ.moment_eq] using hm r
  · exact absurd hε (M.not_counit_bounded hΔ hS hk hz φ)

theorem not_isFirstDifference_seven_seven (M : MagicUnitary 7 A) (hS : M.ContainsSym)
    (z : Word 7 → ℂ) : ¬ M.IsFirstDifference 7 z := fun hz => by
  obtain ⟨w, hw, hunit⟩ := hz.exists_isExotic
  have hι := M.isRepresentation_average hS
  have hlist := (M.averageState hS).hasListBound_exact (by norm_num) (by norm_num) _ _ hι
  have hgap := oddGap_le (m := 3) (by norm_num) hι (by norm_num) hw hunit hz.isFreeBelow
    fun p z hp hz' => by
      obtain rfl : p = 2 := by omega
      exact hz'.norm_dot_le_of_subspace (by norm_num) hz.isFreeBelow hlist.reverse hlist (by norm_num)
        (by norm_num) vertexFree (fun L hL => by convert M.project_mem_vertexFree hS hL using 2)
        (by norm_num) (fun c hc hcS => M.norm_dot_sq_le hS hc hcS)
        (by exact_mod_cast refined_seven_bound.1)
  exact absurd (by exact_mod_cast hgap) (not_le.2 refined_seven_bound.2)

theorem not_isFirstDifference_seven_eight (M : MagicUnitary 7 A) (hS : M.ContainsSym)
    (z : Word 7 → ℂ) : ¬ M.IsFirstDifference 8 z := fun hz => by
  obtain ⟨φ⟩ := M.nonempty_spectralState_transposition (by norm_num) hS
  have hx : ((7 : ℕ) : ℝ) - 2 = 5 := by norm_num
  rw [hx] at φ
  obtain ⟨w, hw, hunit⟩ := hz.exists_isExotic
  obtain ⟨H, _, _, ι, hι⟩ := φ.exists_representation
  have := splitComparison (j := 1) (by norm_num) hι
    (φ.hasListBound_exact (by norm_num) (by norm_num) H ι hι) le_rfl hw hunit hz.isFreeBelow
  exact not_splitComparison_seven (by exact_mod_cast this)

theorem not_isFirstDifference_seven (M : MagicUnitary 7 A) (hS : M.ContainsSym) {k : ℕ}
    (hk : 7 ≤ k) (z : Word 7 → ℂ) : ¬ M.IsFirstDifference k z := fun hz => by
  obtain rfl | rfl | hk : k = 7 ∨ k = 8 ∨ 9 ≤ k := by omega
  · exact M.not_isFirstDifference_seven_seven hS z hz
  · exact M.not_isFirstDifference_seven_eight hS z hz
  obtain ⟨φ⟩ := M.nonempty_spectralState_transposition (by norm_num) hS
  have hx : ((7 : ℕ) : ℝ) - 2 = 5 := by norm_num
  rw [hx] at φ
  rcases Nat.lt_or_ge k 12 with hk' | hk'
  · have := M.comparison_of_isFirstDifference (by norm_num) (by omega) hz φ
      (φ.hasListBound_exact (by norm_num) (by norm_num))
    exact not_comparison_seven_exact hk (by omega) (by exact_mod_cast this)
  · have := M.comparison_of_isFirstDifference (by norm_num) (by omega) hz φ
      (φ.hasListBound_upper (by norm_num))
    exact not_comparison_seven hk' (by exact_mod_cast this)

theorem not_isFirstDifference_of_eight_le (hN : 8 ≤ N) (hS : M.ContainsSym) {k : ℕ} (hk : 7 ≤ k)
    (z : Word N → ℂ) : ¬ M.IsFirstDifference k z := fun hz => by
  obtain ⟨φ⟩ := M.nonempty_spectralState_transposition (by omega) hS
  exact not_comparison_transposition hN hk
    (M.comparison_of_isFirstDifference (by omega) hk hz φ (φ.hasListBound_upper (by omega)))

theorem not_isFirstDifference (hN : 6 ≤ N) (hΔ : M.HasCoproduct) (hS : M.ContainsSym) {k : ℕ}
    (hk : 7 ≤ k) (z : Word N → ℂ) : ¬ M.IsFirstDifference k z := by
  intro hz
  obtain rfl | rfl | hN : N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  · obtain ⟨x, hx, hx', ⟨φ⟩⟩ := M.exists_spectralState_six hΔ hS hk hz
    rcases Nat.lt_or_ge k 12 with hk' | hk'
    · have := M.comparison_of_isFirstDifference le_rfl hk hz φ
        (φ.hasListBound_exact (by norm_num) (by linarith))
      exact not_comparison_six_exact hx hx' hk (by omega) (by exact_mod_cast this)
    · have := M.comparison_of_isFirstDifference le_rfl hk hz φ (φ.hasListBound_upper (by norm_num))
      exact not_comparison_six hx hx' hk' (by exact_mod_cast this)
  · exact M.not_isFirstDifference_seven hS hk z hz
  · exact M.not_isFirstDifference_of_eight_le hN hS hk z hz

end MagicUnitary

theorem maximal (hN : 6 ≤ N) (M : MagicUnitary N A) (hΔ : M.HasCoproduct) (hS : M.ContainsSym) :
    M.IsClassical ∨ M.IsFull := by
  classical
  by_contra hM
  obtain ⟨hC, hF⟩ := not_or.1 hM
  have hex : ∃ k, ∃ z, M.IsFixed k z ∧
      ¬ ∃ T, IsFree 0 k T ∧ ∀ I, I.length = k → z I = T I [] := by
    by_contra h
    refine hF (M.woronowicz_1988_banicaCollins_2007_tannakaKrein hΔ hS fun k z hz => ?_)
    by_contra hfree
    exact h ⟨k, z, hz, hfree⟩
  obtain ⟨z, hz, hfree⟩ := Nat.find_spec hex
  refine M.not_isFirstDifference hN hΔ hS (k := Nat.find hex) ?_ z ⟨hz, hfree, fun j hj y hy => ?_⟩
  · by_contra hk
    exact hC (MagicUnitary.isClassical_of_fixed_not_free hN hS (by omega) hz hfree)
  · by_contra h
    exact Nat.find_min hex hj ⟨y, hy, h⟩

def ofSix {B : Type*} [CStarAlgebra B] (M : MaxQSub.MagicUnitary B) : MagicUnitary 6 B :=
  ⟨M.u, M.proj, M.row, M.col⟩

def toSix {B : Type*} [CStarAlgebra B] (M : MagicUnitary 6 B) : MaxQSub.MagicUnitary B :=
  ⟨M.u, M.proj, M.row, M.col⟩

theorem maximal_six (B : Type) [CStarAlgebra B] (M : MaxQSub.MagicUnitary B)
    (hΔ : M.HasCoproduct) (hS : M.ContainsSym) : M.IsClassical ∨ M.IsFull :=
  (maximal le_rfl (ofSix M) hΔ hS).imp id fun h f hf B' _ M' => h f hf B' (ofSix M')

end MaxQSub.General
