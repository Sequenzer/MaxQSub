import MaxQSub.General.Assembly
import MaxQSub.General.Cited
import MaxQSub.General.Six
import MaxQSub.General.FiniteExclusion
import MaxQSub.General.LevelSix
import MaxQSub.Main

namespace MaxQSub.General

variable {N : ℕ} {A : Type} [CStarAlgebra A]

theorem not_comparison_transposition (hN : 8 ≤ N) {k : ℕ} (hk : 7 ≤ k) :
    ¬ Comparison N (N - 2) k :=
  not_comparison_of_eight_le (by exact_mod_cast hN) hk

namespace MagicUnitary

variable (M : MagicUnitary N A)

theorem comparison_of_isFirstDifference (hN : 6 ≤ N) {k : ℕ} (hk : 7 ≤ k) {z : Word N → ℂ}
    (hz : M.IsFirstDifference k z) {x : ℝ} (φ : M.SpectralState x) : Comparison N x k := by
  obtain ⟨w, hw, hunit⟩ := hz.exists_isExotic
  exact comparison_of_isExotic (by omega) hk hw hunit hz.isFreeBelow φ

theorem exists_spectralState_six (M : MagicUnitary 6 A) (hΔ : M.HasCoproduct) (hS : M.ContainsSym)
    {k : ℕ} (hk : 7 ≤ k) {z : Word 6 → ℂ} (hz : M.IsFirstDifference k z) :
    ∃ x : ℝ, 237 / 50 ≤ x ∧ x < 6 ∧ Nonempty (M.SpectralState x) := by
  sorry

theorem not_isFirstDifference_seven (M : MagicUnitary 7 A) (hS : M.ContainsSym) {k : ℕ}
    (hk : 7 ≤ k) (z : Word 7 → ℂ) : ¬ M.IsFirstDifference k z := by
  sorry

theorem not_isFirstDifference_of_eight_le (hN : 8 ≤ N) (hS : M.ContainsSym) {k : ℕ} (hk : 7 ≤ k)
    (z : Word N → ℂ) : ¬ M.IsFirstDifference k z := fun hz => by
  obtain ⟨φ⟩ := M.nonempty_spectralState_transposition (by omega) hS
  exact not_comparison_transposition hN hk (M.comparison_of_isFirstDifference (by omega) hk hz φ)

theorem not_isFirstDifference (hN : 6 ≤ N) (hΔ : M.HasCoproduct) (hS : M.ContainsSym) {k : ℕ}
    (hk : 7 ≤ k) (z : Word N → ℂ) : ¬ M.IsFirstDifference k z := by
  intro hz
  obtain rfl | rfl | hN : N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  · obtain ⟨x, hx, hx', ⟨φ⟩⟩ := M.exists_spectralState_six hΔ hS hk hz
    exact not_comparison_six hx hx' hk
      (by exact_mod_cast M.comparison_of_isFirstDifference le_rfl hk hz φ)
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
