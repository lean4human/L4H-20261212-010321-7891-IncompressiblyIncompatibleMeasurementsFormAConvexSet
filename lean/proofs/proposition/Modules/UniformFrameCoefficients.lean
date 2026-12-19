-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Incompressible

variable {ι α β : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

private noncomputable def synthesis (G : ι → Matrix α α ℂ) :
    (ι → ℝ) →ₗ[ℝ] Matrix α α ℂ where
  toFun c := ∑ i, c i • G i
  map_add' a b := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    ← smul_smul, Finset.smul_sum]

/-- A finite family spanning all Hermitian matrices admits a uniform bound
for the coefficients needed for any norm-bounded Hermitian matrix. -/
theorem uniform_coefficients_of_hermitian_span (G : ι → Matrix α α ℂ)
    (hG : ∀ M : Matrix α α ℂ, M.IsHermitian → ∃ c : ι → ℝ, (∑ i, c i • G i) = M)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Matrix α α ℂ, M.IsHermitian → ‖M‖ ≤ R →
      ∃ c : ι → ℝ, (∀ i, |c i| ≤ C) ∧ (∑ i, c i • G i) = M := by
  let A := synthesis G
  obtain ⟨B, hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  let L : LinearMap.range A →L[ℝ] (ι → ℝ) :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  refine ⟨‖L‖*R, mul_nonneg (by positivity) hR, ?_⟩
  intro M hM hnorm
  obtain ⟨c, hc⟩ := hG M hM
  let u : LinearMap.range A := ⟨M, ⟨c, hc⟩⟩
  refine ⟨L u, ?_, ?_⟩
  · intro i
    calc |L u i| = ‖L u i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L u‖ := norm_le_pi_norm (L u) i
      _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
      _ ≤ ‖L‖ * R := mul_le_mul_of_nonneg_left hnorm (by positivity)
  · have e := LinearMap.congr_fun hB u
    have eqn := congrArg Subtype.val e
    exact eqn

theorem norm_complement_perturbation_le (V : Matrix α β ℂ) (hV : Vᴴ * V = 1)
    (J : Matrix α α ℂ) :
    ‖(1 / 2 : ℂ) • (J * (1 - V * Vᴴ) + (1 - V * Vᴴ) * J)‖ ≤ ‖J‖ := by
  let P := 1 - V * Vᴴ
  have hPs : star P = P := by simp [P, Matrix.star_eq_conjTranspose]
  have hP2 : P * P = P := by
    have hQ : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      rw [← Matrix.mul_assoc (V * Vᴴ) V Vᴴ, Matrix.mul_assoc V Vᴴ V, hV, Matrix.mul_one]
    simp only [P, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hQ, sub_self, sub_zero]
  have hPn : ‖P‖ ≤ 1 := by
    have h := CStarRing.norm_star_mul_self (x := P)
    rw [hPs, hP2] at h
    nlinarith [norm_nonneg P]
  change ‖(1 / 2 : ℂ) • (J * P + P * J)‖ ≤ ‖J‖
  rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1/2 by norm_num]
  have h₁ := (norm_mul_le J P).trans (mul_le_of_le_one_right (norm_nonneg J) hPn)
  have h₂ := (norm_mul_le P J).trans (mul_le_of_le_one_left (norm_nonneg J) hPn)
  linarith [norm_add_le (J * P) (P * J)]


end Incompressible
