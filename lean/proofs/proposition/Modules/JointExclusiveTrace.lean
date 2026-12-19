-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import RankOnePositiveParts

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
private theorem positive_part_of_sum {ι' : Type*} [DecidableEq ι']
    (J : ι' → Matrix α α ℂ) (hJ : ∀ a, (J a).PosSemidef)
    {s : Finset ι'} {a : ι'} (ha : a ∈ s) :
    ((∑ b ∈ s, J b) - J a).PosSemidef := by
  rw [← Finset.sum_erase_add _ _ ha, add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ fun b _ => hJ b

/-- A trace separating one rank-one parent effect from the others is
nonnegative on the additional binary effect of any compatible family. -/
theorem trace_nonneg_of_compatible_fixed_rank_one
    (zeroLabel : ι) (v : ι → α → ℂ) (c : ι → ℝ)
    (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hLines : ∀ i j, i ≠ j → ∀ r s : ℝ, 0 < r → 0 < s →
      r • vecMulVec (v i) (star (v i)) ≠ s • vecMulVec (v j) (star (v j)))
    (G : ι → Matrix α α ℂ) (hG : ∀ i, G i = c i • vecMulVec (v i) (star (v i)))
    (hSum : ∑ i, G i = 1) (F B : Matrix α α ℂ)
    (hSep : ∀ i, (F * vecMulVec (v i) (star (v i))).trace =
      if i = zeroLabel then 1 else 0)
    (J : (ι → Fin 2) → Matrix α α ℂ)
    (hJ : ∀ a, (J a).PosSemidef) (hJsum : ∑ a, J a = 1)
    (hFixed : ∀ i, i ≠ zeroLabel → (∑ a with a i = 1, J a) = G i)
    (hB : (∑ a with a zeroLabel = 1, J a) = B) :
    0 ≤ (F * B).trace.re := by
  classical
  let regular := Finset.univ.erase zeroLabel
  let noSetting (a : ι → Fin 2) : Prop := ∀ i, i ≠ zeroLabel → a i ≠ 1
  have bound (a : ι → Fin 2) (i : ι) (hi : i ≠ zeroLabel) (ha : a i = 1) :
      (G i - J a).PosSemidef := by
    rw [← hFixed i hi]
    exact positive_part_of_sum J hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  have part (a : ι → Fin 2) (i : ι) (hi : i ≠ zeroLabel) (ha : a i = 1) :
      ∃ r : ℝ, 0 ≤ r ∧ J a = r • vecMulVec (v i) (star (v i)) := by
    have h := bound a i hi ha
    rw [hG] at h
    exact positive_part_of_unit_outer (v i) (hv i) (c i) (J a) (hJ a) h
  have unique (a : ι → Fin 2) (hNZ : J a ≠ 0)
      (i j : ι) (hi : i ≠ zeroLabel) (hj : j ≠ zeroLabel)
      (hai : a i = 1) (haj : a j = 1) : i = j := by
    by_contra hn
    obtain ⟨r, hr, er⟩ := part a i hi hai
    obtain ⟨s, hs, es⟩ := part a j hj haj
    have hr' : 0 < r := lt_of_le_of_ne hr (by
      intro h
      exact hNZ (by rw [er, ← h, zero_smul]))
    have hs' : 0 < s := lt_of_le_of_ne hs (by
      intro h
      exact hNZ (by rw [es, ← h, zero_smul]))
    exact hLines i j hn r s hr' hs' (er.symm.trans es)
  have each (a : ι → Fin 2) :
      (if noSetting a then J a else 0) +
        ∑ i ∈ regular, (if a i = 1 then J a else 0) = J a := by
    by_cases hz : J a = 0
    · simp [hz]
    by_cases hn : noSetting a
    · rw [ite_eq_left hn, add_eq_left]
      exact Finset.sum_eq_zero (fun i hi => ite_eq_right (hn i (Finset.mem_erase.mp hi).1))
    · unfold noSetting at hn
      push Not at hn
      obtain ⟨i, hi, ha⟩ := hn
      have hir : i ∈ regular := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      change (if noSetting a then J a else 0) + _ = _
      have hn' : ¬ noSetting a := fun hh => (hh i hi) ha
      rw [ite_eq_right hn', zero_add, Finset.sum_eq_single_of_mem i hir, ite_eq_left ha]
      intro j hj hji
      exact ite_eq_right (fun hb => hji (unique a hz j i (Finset.mem_erase.mp hj).1 hi hb ha))
  have hfiber : (∑ a with noSetting a, J a) = G zeroLabel := by
    have htot :
        (∑ a with noSetting a, J a) + (∑ i ∈ regular, G i) = ∑ a, J a := by
      calc
        _ = (∑ a, if noSetting a then J a else 0) +
            (∑ i ∈ regular, ∑ a, if a i = 1 then J a else 0) := by
              rw [Finset.sum_filter]
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              rw [← Finset.sum_filter, hFixed i (Finset.mem_erase.mp hi).1]
        _ = ∑ a, ((if noSetting a then J a else 0) +
              ∑ i ∈ regular, if a i = 1 then J a else 0) := by
              rw [Finset.sum_add_distrib]
              exact congrArg (fun Y : Matrix α α ℂ => _ + Y) Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun a _ => each a
    have e : (∑ i ∈ regular, G i) + G zeroLabel = 1 := by
      simpa only [regular, hSum] using Finset.sum_erase_add Finset.univ G (Finset.mem_univ zeroLabel)
    rw [hJsum, ← e, add_comm (∑ i ∈ regular, G i)] at htot
    exact add_right_cancel htot
  have trace_nonneg (a : ι → Fin 2) : 0 ≤ (F * J a).trace.re := by
    by_cases hn : noSetting a
    · have hh := positive_part_of_sum J hJ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hn⟩)
      rw [hfiber, hG] at hh
      obtain ⟨r, hr, he⟩ := positive_part_of_unit_outer (v zeroLabel) (hv zeroLabel)
        (c zeroLabel) (J a) (hJ a) hh
      rw [he, Matrix.mul_smul, Matrix.trace_smul, hSep, ite_eq_left rfl]
      simpa using hr
    · unfold noSetting at hn
      push Not at hn
      obtain ⟨i, hi, ha⟩ := hn
      obtain ⟨r, hr, he⟩ := part a i hi ha
      rw [he, Matrix.mul_smul, Matrix.trace_smul, hSep, ite_eq_right hi, smul_zero, Complex.zero_re]
  rw [← hB, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => trace_nonneg a


end Incompressible
