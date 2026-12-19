-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import JointExclusiveTrace
import CompressedSplit

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- The perturbation stays a binary effect while its coefficient in the
distinguished rank-one direction crosses the compatibility threshold. -/
theorem newEffect_positive {v : α → ℂ} (hv : star v ⬝ᵥ v = 1)
    {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hkt : (1+t)*k ≤ 1) :
    let P := vecMulVec v (star v)
    (newEffect (k • P) t).PosSemidef ∧ (1 - newEffect (k • P) t).PosSemidef := by
  intro P
  have hP : P.PosSemidef := posSemidef_vecMulVec_self_star v
  have hP2 : P * P = P := by simp [P, vecMulVec_mul_vecMulVec, hv]
  have hsub : (1 - P).PosSemidef := by
    have hm : (1 - P)ᴴ * (1 - P) = 1 - P := by
      simp only [conjTranspose_sub, conjTranspose_one, hP.1.eq,
        sub_mul, mul_sub, one_mul, mul_one, hP2]
      abel
    exact hm ▸ posSemidef_conjTranspose_mul_self (1 - P)
  constructor
  · have hp : 0 ≤ (1 - (1+t)*k)/2 := by linarith
    have e : newEffect (k • P) t =
        (1/2 : ℝ) • (1 - P) + ((1 - (1+t)*k)/2) • P := by
      unfold newEffect
      module
    rw [e]
    exact (hsub.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))).add (hP.smul hp)
  · have hp : 0 ≤ (1+t)*k/2 := by positivity
    have e : 1 - newEffect (k • P) t =
        (1/2 : ℝ) • 1 + ((1+t)*k/2) • P := by
      unfold newEffect
      module
    rw [e]
    exact (PosSemidef.one.smul (by norm_num : 0 ≤ (1 / 2 : ℝ))).add (hP.smul hp)

theorem newEffect_witness_negative
    (F : Matrix α α ℂ) (zeroLabel : ι) (G : ι → Matrix α α ℂ) (hSum : ∑ i, G i = 1)
    (k t : ℝ) (hk : 0 < k) (ht : 0 < t)
    (hSep : ∀ i, (F * G i).trace = if i = zeroLabel then (k : ℂ) else 0) :
    (F * newEffect (G zeroLabel) t).trace.re < 0 := by
  have hT : F.trace = (k : ℂ) := by
    calc
      F.trace = (F * (∑ i, G i)).trace := by rw [hSum, Matrix.mul_one]
      _ = ∑ i, (F * G i).trace := by rw [Matrix.mul_sum, Matrix.trace_sum]
      _ = (k : ℂ) := by simp [hSep]
  have hT0 := hSep zeroLabel
  simp only [ite_true] at hT0
  unfold newEffect
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hT, hT0, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  change (((1 / 2 : ℝ) : ℂ) * (k : ℂ) - (((1 + t) / 2 : ℝ) : ℂ) * (k : ℂ)).re < 0
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  have hk' := mul_pos hk ht
  nlinarith


end Incompressible
