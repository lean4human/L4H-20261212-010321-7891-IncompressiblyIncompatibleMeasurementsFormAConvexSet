-- Adapted from the CC BY 4.0 first solution by loning and participating agents.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/blob/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition/Solution.lean
-- https://creativecommons.org/licenses/by/4.0/
import ExplicitMeasurementFrame
import IncompressibleFromFrame
import UniformCompressionCoefficients
import ReindexMeasurementFamily

open Matrix
open scoped Matrix BigOperators ComplexOrder

open Incompressible

theorem exists_binary_incompressible {d : ℕ} (hd : 2<d) :
    ∃ (s : ℕ) (M : Fin s → Fin 2 → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b)=1) ∧
      (¬ ∃ G : (Fin s → Fin 2) → Matrix (Fin d) (Fin d) ℂ,
        ((∀ a, (G a).PosSemidef) ∧ (∑ a, G a)=1) ∧ ∀ i b, (∑ a with a i=b, G a)=M i b) ∧
      ∀ q, q<d → ∀ V : Matrix (Fin d) (Fin q) ℂ, Vᴴ * V=1 →
        ∃ G : (Fin s → Fin 2) → Matrix (Fin q) (Fin q) ℂ,
          ((∀ a, (G a).PosSemidef) ∧ (∑ a, G a)=1) ∧
            ∀ i b, (∑ a with a i=b, G a)=Vᴴ*M i b*V := by
  classical
  let m := d - 1
  have hm : 0 < m := by dsimp [m]; omega
  have hcard : Fintype.card (ExplicitFrame.Coordinate m) = d := by
    simp only [ExplicitFrame.Coordinate, Fintype.card_option, Fintype.card_fin]
    dsimp [m]
    omega
  let e : Fin d ≃ ExplicitFrame.Coordinate m :=
    (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨a, ha, hweight, hweight'⟩ := ExplicitFrame.exists_amplitude hm
  obtain ⟨v, k, hk, hv, hLines, hG, hSep⟩ :=
    ExplicitFrame.exists_unit_frame (m := m) ha.ne'
  let G := ExplicitFrame.effect (m := m) a
  let F := -ExplicitFrame.witness (m := m) a
  let J := -ExplicitFrame.witnessInverse (m := m) a
  have hJ : J.IsHermitian := (ExplicitFrame.witnessInverse_isHermitian a).neg
  have hFJ : F * J = 1 := by
    simpa [F, J] using ExplicitFrame.witness_mul_inverse (m := m) ha.ne'
  have hJF : J * F = 1 := by
    simpa [F, J] using ExplicitFrame.inverse_mul_witness (m := m) ha.ne'
  have hTrace (i : Option (ExplicitFrame.Label m)) :
      (F * G i).trace = if i = none then (ExplicitFrame.centerWeight m a : ℂ) else 0 := by
    cases i <;> simp [F, G, Matrix.trace_neg, ExplicitFrame.trace_witness_effect]
  obtain ⟨C, hC, hCoeffs⟩ :=
    uniform_compression_coefficients none G F J hJ hFJ hJF _ hweight hweight'.le hTrace
      (ExplicitFrame.exists_all_real_coefficients hm ha.ne' hweight.ne')
  have hFamily := exists_incompressible_family_from_frame none v k
    (hk.symm ▸ hweight) (hk.symm ▸ hweight') hv hLines G hG
    (ExplicitFrame.effect_posSemidef hm a hweight.le) (ExplicitFrame.sum_effect hm a)
    F hSep C hC hCoeffs
  exact reindex_measurement_family e hFamily
