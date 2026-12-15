import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

namespace MaxQSub.General

section Polynomials

variable {K : Type*} [Field K]

def dimension (y : K) : ℕ → K
  | 0 => 1
  | 1 => y - 1
  | n + 2 => (y - 2) * dimension y (n + 1) - dimension y n

def endedDimension (y : K) : ℕ → K
  | 0 => 1
  | 1 => y - 2
  | n + 2 => (y - 2) * endedDimension y (n + 1) - endedDimension y n

def dimensionRatio (N x : K) (i : ℕ) : K := dimension x i / dimension N i

def endedRatio (N x : K) (i : ℕ) : K := endedDimension x i / endedDimension N i

def sharedFactor (N : K) (i : ℕ) : K := N - 2 * N * endedDimension N (i - 1) / dimension N i

def doubledFactor (N : K) (i : ℕ) : K := 1 - 2 * dimension N (i - 1) / (N * endedDimension N (i - 1))

def upperBound (N x : K) (s : ℕ) : K :=
  if Even s then
    dimension N (s / 2 - 1) * ((N - x) * ((N - 2) ^ 2 - x) / ((N - 1) * (N - 2)))
  else x * (1 - x / N) * endedDimension N (s / 2)

def lowerBound (N x : K) (U : ℕ → K) (s : ℕ) : K :=
  if Even s then U (s - 1) / doubledFactor N (s / 2)
  else x ^ 2 * U (s - 1) / sharedFactor N (s / 2)

def evenMass (N : K) (m : ℕ) : K :=
  (1 / endedDimension N (m - 1) - 1 / endedDimension N m) / N

def sharedLength (m : ℕ) : ℕ := if Even m then m / 2 - 1 else (m + 1) / 2

end Polynomials

noncomputable def operatorBound (N : ℝ) (m : ℕ) : ℝ :=
  let s := sharedFactor N (sharedLength m) * evenMass N m
  (√s + √(s + 4 / dimension N m)) / 2

noncomputable def EvenComparison (N x : ℝ) (U : ℕ → ℝ) (m : ℕ) : Prop :=
  x ^ 2 * (endedRatio N x (m - 1) - endedRatio N x m) ^ 2 / (N ^ 2 * evenMass N m) ≤
    (if Even m then x ^ 2 / sharedFactor N (m / 2 - 1) else 1 / doubledFactor N ((m - 1) / 2)) *
        U m ^ 2 * operatorBound N m ^ 2 +
      U (m - 1) *
        (if Even m then dimension N (m / 2 + 1) * (1 - dimensionRatio N x 1 ^ 2)
          else U (m + 2) + lowerBound N x U (m + 2)) / dimension N (m - 1)

noncomputable def OddComparison (N x : ℝ) (U : ℕ → ℝ) (m : ℕ) : Prop :=
  (dimensionRatio N x m - dimensionRatio N x (m + 1)) ^ 2 /
        (1 / dimension N m - 1 / dimension N (m + 1)) * (if Even m then 1 else x ^ 2 / N) ≤
    max (lowerBound N x U m / dimension N (m - 1)) (U m / dimension N m) *
        U (m + 2) +
      U m / dimension N m * lowerBound N x U (m + 2)

noncomputable def SplitComparison (N x : ℝ) (U : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ c ≥ 0, ∀ ε > 0, ε ^ 2 ≤ 1 / dimension N m → ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s ^ 2 + t ^ 2 = 1 ∧
    (c - ε) ^ 2 ≤ 1 / dimension N m + c * s * √(sharedFactor N (m / 2 - 1) * evenMass N m) ∧
    x * (endedRatio N x (m - 1) - endedRatio N x m) / N ≤
      c * s * √(x ^ 2 / sharedFactor N (m / 2 - 1) * evenMass N m) * U m +
        t * √(evenMass N m * (U (m - 1) * (U (m + 2) + lowerBound N x U (m + 2)) /
          dimension N (m - 1)))

def Comparison (N x : ℝ) (U : ℕ → ℝ) (k : ℕ) : Prop :=
  if Even k then EvenComparison N x U (k / 2) else OddComparison N x U (k / 2)

end MaxQSub.General
