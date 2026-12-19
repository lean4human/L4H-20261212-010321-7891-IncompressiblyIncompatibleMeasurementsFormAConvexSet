-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem smaller_positive_kills_kernel {A B : Matrix α α ℂ}
    (hB : B.PosSemidef) (hAB : (A - B).PosSemidef) (x : α → ℂ)
    (hx : A *ᵥ x = 0) : B *ᵥ x = 0 := by
  have h := hAB.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, dotProduct_sub, hx, dotProduct_zero, zero_sub] at h
  exact hB.dotProduct_mulVec_zero_iff.mp
    (le_antisymm (neg_nonneg.mp h) (hB.dotProduct_mulVec_nonneg x))

/-- A positive part of a nonnegative multiple of a rank-one projection
is itself a nonnegative multiple of the same projection. -/
theorem positive_part_of_unit_outer (v : α → ℂ) (hv : star v ⬝ᵥ v = 1)
    (c : ℝ) (B : Matrix α α ℂ)
    (hB : B.PosSemidef) (hAB : (c • vecMulVec v (star v) - B).PosSemidef) :
    ∃ b : ℝ, 0 ≤ b ∧ B = b • vecMulVec v (star v) := by
  let P := vecMulVec v (star v)
  have hP : P.IsHermitian := (posSemidef_vecMulVec_self_star v).isHermitian
  have hP2 : P * P = P := by
    simp [P, vecMulVec_mul_vecMulVec, hv]
  have hAC : (c • P) * (1 - P) = 0 := by
    simp [Matrix.mul_sub, hP2]
  have hBC : B * (1 - P) = 0 := by
    apply Matrix.mulVec_injective
    funext x
    have hkill : (c • P) *ᵥ ((1 - P) *ᵥ x) = 0 := by
      rw [mulVec_mulVec, hAC, zero_mulVec]
    rw [zero_mulVec, ← mulVec_mulVec]
    exact smaller_positive_kills_kernel hB hAB ((1 - P) *ᵥ x) hkill
  have hBP : B * P = B := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hBC
    exact hBC.symm
  have hPB := congrArg Matrix.conjTranspose hBP
  rw [conjTranspose_mul, hP.eq, hB.1.eq] at hPB
  have hPBP : P * B * P = B := by rw [hPB, hBP]
  let z := star v ⬝ᵥ (B *ᵥ v)
  have hz : 0 ≤ z := hB.dotProduct_mulVec_nonneg v
  have hzre : (z.re : ℂ) = z := by
    apply Complex.ext
    · simp
    · simpa using (Complex.nonneg_iff.mp hz).2
  refine ⟨z.re, (Complex.nonneg_iff.mp hz).1, ?_⟩
  rw [← hPBP]
  change vecMulVec v (star v) * B * vecMulVec v (star v) =
    (z.re : ℝ) • vecMulVec v (star v)
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, vecMulVec_smul]
  change z • vecMulVec v (star v) = _
  exact congrArg (fun a : ℂ => a • vecMulVec v (star v)) hzre.symm


end Incompressible
