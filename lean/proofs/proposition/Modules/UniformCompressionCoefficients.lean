-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import CompressionComplement
import UniformFrameCoefficients

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Incompressible

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- A dual witness isolates one coefficient of a uniformly bounded, vanishing
linear combination after every proper isometric compression. -/
theorem uniform_compression_coefficients
    (zeroLabel : ι) (G : ι → Matrix α α ℂ) (F J : Matrix α α ℂ)
    (hJ : J.IsHermitian) (hFJ : F * J = 1) (hJF : J * F = 1)
    (k : ℝ) (hk : 0 < k) (hk' : k ≤ 1)
    (hTrace : ∀ i, (F * G i).trace = if i = zeroLabel then (k : ℂ) else 0)
    (hSpan : ∀ X : Matrix α α ℂ, X.IsHermitian →
      ∃ c : ι → ℝ, (∑ i, c i • G i) = X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (V : Matrix α (Fin q) ℂ),
      q < Fintype.card α → Vᴴ * V = 1 →
      ∃ c : ι → ℝ, (∀ i, |c i| ≤ C) ∧ 1 ≤ c zeroLabel ∧
        (∑ i, c i • (Vᴴ * G i * V)) = 0 := by
  obtain ⟨C, hC, hBound⟩ :=
    uniform_coefficients_of_hermitian_span G hSpan ‖J‖ (norm_nonneg _)
  refine ⟨C, hC, ?_⟩
  intro q V hq hV
  let P := 1 - V * Vᴴ
  let H := (1 / 2 : ℂ) • (J * P + P * J)
  have hH : H.IsHermitian ∧ Vᴴ * H * V = 0 ∧
      (F * H).trace = (Fintype.card α : ℂ) - (q : ℂ) := by
    simpa only [Fintype.card_fin] using hermitian_complement_perturbation V hV J F hJ hFJ hJF
  obtain ⟨c, hc, hcH⟩ := hBound H hH.1 (norm_complement_perturbation_le V hV J)
  refine ⟨c, hc, ?_, ?_⟩
  · have hproduct : (c zeroLabel : ℂ) * k = (Fintype.card α : ℂ) - (q : ℂ) := by
      calc
        _ = ∑ i, (c i : ℂ) * (F * G i).trace := by
          simp [hTrace, mul_ite]
        _ = (F * H).trace := by
          rw [← hcH, Matrix.mul_sum, Matrix.trace_sum]
          simp [Matrix.trace_smul]
        _ = _ := hH.2.2
    have hr : c zeroLabel * k = (Fintype.card α : ℝ) - (q : ℝ) := by
      simpa using congrArg Complex.re hproduct
    have hq' : (q : ℝ) + 1 ≤ (Fintype.card α : ℝ) := by exact_mod_cast hq
    by_contra! h
    have := mul_lt_mul_of_pos_right h hk
    linarith
  · calc
      _ = Vᴴ * (∑ i, c i • G i) * V := by
        simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hcH, hH.2.1]


end Incompressible
