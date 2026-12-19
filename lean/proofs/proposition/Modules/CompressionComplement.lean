-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The Hermitian part of a product with the complementary projection
compresses to zero and has a prescribed trace against the inverse. -/
theorem hermitian_complement_perturbation (V : Matrix α β ℂ) (hV : Vᴴ * V = 1)
    (J F : Matrix α α ℂ) (hJ : J.IsHermitian) (hFJ : F * J = 1) (hJF : J * F = 1) :
    let P := 1 - V * Vᴴ
    let H := (1 / 2 : ℂ) • (J * P + P * J)
    H.IsHermitian ∧ Vᴴ * H * V = 0 ∧
      (F * H).trace = (Fintype.card α : ℂ) - (Fintype.card β : ℂ) := by
  intro P H
  have hPH : P.IsHermitian := by
    simp [P, Matrix.IsHermitian]
  have hPV : P * V = 0 := by
    dsimp only [P]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]
  have hVP : Vᴴ * P = 0 := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV, Matrix.one_mul, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian]
    simp [H, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hPH.eq, hJ.eq, add_comm]
  · change Vᴴ * ((1 / 2 : ℂ) • (J * P + P * J)) * V = 0
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    have e₁ : Vᴴ * (J * P) * V = 0 := by
      rw [Matrix.mul_assoc Vᴴ, Matrix.mul_assoc J, hPV, Matrix.mul_zero, Matrix.mul_zero]
    have e₂ : Vᴴ * (P * J) * V = 0 := by
      rw [← Matrix.mul_assoc Vᴴ, hVP, Matrix.zero_mul, Matrix.zero_mul]
    rw [e₁, e₂, add_zero, smul_zero]
  · change (F * ((1 / 2 : ℂ) • (J * P + P * J))).trace = _
    have e₁ : (F * (J * P)).trace = P.trace := by
      rw [← Matrix.mul_assoc, hFJ, Matrix.one_mul]
    have e₂ : (F * (P * J)).trace = P.trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (F * P) J,
        ← Matrix.mul_assoc, hJF, Matrix.one_mul]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, e₁, e₂]
    have htr : P.trace = (Fintype.card α : ℂ) - (Fintype.card β : ℂ) := by
      rw [show P = 1 - V * Vᴴ from rfl, Matrix.trace_sub,
        Matrix.trace_mul_comm V Vᴴ, hV, Matrix.trace_one, Matrix.trace_one]
    rw [← htr, smul_eq_mul]
    ring

end Incompressible
