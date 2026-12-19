-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable def newEffect (G₀ : Matrix α α ℂ) (t : ℝ) : Matrix α α ℂ :=
  (1 / 2 : ℝ) • 1 - ((1 + t) / 2) • G₀

noncomputable def splitCoefficient (zeroLabel : ι) (t : ℝ) (c : ι → ℝ) (i : ι) : ℝ :=
  if i = zeroLabel then t*(c i - 1/2) else 1/2 + t*c i

omit [Fintype β] in
theorem newEffect_compress_eq_split (V : Matrix α β ℂ) (hV : Vᴴ * V = 1)
    (zeroLabel : ι) (G : ι → Matrix α α ℂ) (hSum : ∑ i, G i = 1)
    (t : ℝ) (c : ι → ℝ)
    (hzero : (∑ i, c i • (Vᴴ * G i * V)) = 0) :
    (Vᴴ * newEffect (G zeroLabel) t * V) =
      ∑ i, splitCoefficient zeroLabel t c i • (Vᴴ * G i * V) := by
  let C (i : ι) := Vᴴ * G i * V
  have hCs : ∑ i, C i = 1 := by
    dsimp only [C]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hSum, Matrix.mul_one, hV]
  have he (i : ι) :
      splitCoefficient zeroLabel t c i • C i =
        (1/2 : ℝ) • C i + t • (c i • C i) -
          (if i = zeroLabel then ((1+t)/2) • C zeroLabel else 0) := by
    by_cases hi : i = zeroLabel
    · subst i
      simp only [splitCoefficient, ite_true, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
    · simp only [splitCoefficient, hi, ite_false, sub_zero, smul_smul, add_smul]
  change _ = ∑ i, splitCoefficient zeroLabel t c i • C i
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hCs]
  change _ = (1/2 : ℝ) • 1 + t • (∑ i, c i • (Vᴴ * G i * V)) - ((1+t)/2) • C zeroLabel
  rw [hzero, smul_zero, add_zero]
  simp only [newEffect, C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hV]


end Incompressible
