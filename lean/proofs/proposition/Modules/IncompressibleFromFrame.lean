-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import EffectThreshold
import BinaryParentSplit

open Matrix
open scoped Matrix ComplexOrder

namespace Incompressible

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  [Fintype ι] [DecidableEq ι]

noncomputable def binaryMeasurements
    (zeroLabel : ι) (G : ι → Matrix α α ℂ) (t : ℝ) (i : ι) (b : Fin 2) :
    Matrix α α ℂ :=
  let E := if i = zeroLabel then newEffect (G zeroLabel) t else G i
  if b = 1 then E else 1 - E

private theorem threshold_choice {k B : ℝ} (hk : 0 < k) (hk1 : k < 1) (hB : 0 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ (1+t)*k ≤ 1 ∧ t*B ≤ 1/4 := by
  let t₁ := (1-k)/(2*k)
  let t₂ := 1/(4*(1+B))
  let t := min t₁ t₂
  have hden : 0 < 2*k := by positivity
  have ht₁ : 0 < t₁ := div_pos (sub_pos.mpr hk1) hden
  have ht₂ : 0 < t₂ := by unfold t₂; positivity
  have e₁ : t₁*k = (1-k)/2 := by
    unfold t₁
    field_simp [hk.ne']
  have e₂ : t₂*B ≤ 1/4 := by
    unfold t₂
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+B))).mpr
    linarith
  refine ⟨t, lt_min ht₁ ht₂, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (min_le_left t₁ t₂) hk.le
    change t*k ≤ _ at h
    nlinarith
  · exact (mul_le_mul_of_nonneg_right (min_le_right t₁ t₂) hB).trans e₂

/-- If the discarded subspace can be expanded in fixed frame coordinates
with a uniformly positive distinguished coordinate, one family works
simultaneously for every isometry of the smaller dimension. -/
theorem exists_incompressible_family_from_frame
    (zeroLabel : ι) (v : ι → α → ℂ) (k : ι → ℝ)
    (hku : 0 < k zeroLabel) (hku' : k zeroLabel < 1)
    (hv : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hLines : ∀ i j, i ≠ j → ∀ r s : ℝ, 0 < r → 0 < s →
      r • vecMulVec (v i) (star (v i)) ≠ s • vecMulVec (v j) (star (v j)))
    (G : ι → Matrix α α ℂ) (hG : ∀ i, G i = k i • vecMulVec (v i) (star (v i)))
    (hGpos : ∀ i, (G i).PosSemidef) (hSum : ∑ i, G i = 1)
    (F : Matrix α α ℂ)
    (hSep : ∀ i, (F * vecMulVec (v i) (star (v i))).trace =
      if i = zeroLabel then 1 else 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hCoeffs : ∀ (q : ℕ) (V : Matrix α (Fin q) ℂ), q < Fintype.card α → Vᴴ * V = 1 → ∃ c : ι → ℝ,
      (∀ i, |c i| ≤ C) ∧ 1 ≤ c zeroLabel ∧
      (∑ i, c i • (Vᴴ * G i * V)) = 0) :
    ∃ M : ι → Fin 2 → Matrix α α ℂ,
      (∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b) = 1) ∧
      (¬ ∃ J : (ι → Fin 2) → Matrix α α ℂ,
        (∀ a, (J a).PosSemidef) ∧ (∑ a, J a) = 1 ∧
        ∀ i b, (∑ a with a i = b, J a) = M i b) ∧
      ∀ (q : ℕ) (V : Matrix α (Fin q) ℂ), q < Fintype.card α → Vᴴ * V = 1 →
        ∃ J : (ι → Fin 2) → Matrix (Fin q) (Fin q) ℂ,
          (∀ a, (J a).PosSemidef) ∧ (∑ a, J a) = 1 ∧
          ∀ i b, (∑ a with a i = b, J a) = Vᴴ * M i b * V := by
  classical
  obtain ⟨t, ht, hkt, htC⟩ := threshold_choice hku hku' hC
  let M := binaryMeasurements zeroLabel G t
  let E (i : ι) := if i = zeroLabel then newEffect (G zeroLabel) t else G i
  have heff (i : ι) : (E i).PosSemidef ∧ (1 - E i).PosSemidef := by
    by_cases hi : i = zeroLabel
    · subst i
      simpa only [E, ite_true, hG zeroLabel] using newEffect_positive
        (hv zeroLabel) hku.le ht.le hkt
    · have hrest : (1 - G i).PosSemidef := by
        rw [← hSum, ← Finset.sum_erase_add Finset.univ G (Finset.mem_univ i),
          add_sub_cancel_right]
        exact Matrix.posSemidef_sum _ fun j _ => hGpos j
      simpa only [E, hi, ite_false] using And.intro (hGpos i) hrest
  refine ⟨M, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro b
      fin_cases b
      · simpa [M, binaryMeasurements, E] using (heff i).2
      · simpa [M, binaryMeasurements, E] using (heff i).1
    · rw [Fin.sum_univ_two]
      simp [M, binaryMeasurements]
  · intro h
    obtain ⟨J, hJ, hJsum, hMarg⟩ := h
    have hFixed (i : ι) (hi : i ≠ zeroLabel) : (∑ a with a i = 1, J a) = G i := by
      simpa [M, binaryMeasurements, hi] using hMarg i 1
    have hNew : (∑ a with a zeroLabel = 1, J a) = newEffect (G zeroLabel) t := by
      simpa [M, binaryMeasurements] using hMarg zeroLabel 1
    have hpos := trace_nonneg_of_compatible_fixed_rank_one zeroLabel v k hv hLines
      G hG hSum F _ hSep J hJ hJsum hFixed hNew
    have hSepG (i : ι) : (F * G i).trace =
        if i = zeroLabel then (k zeroLabel : ℂ) else 0 := by
      rw [hG, Matrix.mul_smul, Matrix.trace_smul, hSep]
      by_cases hi : i = zeroLabel
      · subst i
        simp
      · simp [hi]
    have hneg := newEffect_witness_negative F zeroLabel G hSum _ t hku ht hSepG
    exact (not_lt_of_ge hpos) hneg
  · intro q V hq hV
    obtain ⟨c, hc, hcz, hczero⟩ := hCoeffs q V hq hV
    let D (i : ι) := Vᴴ * G i * V
    let r := splitCoefficient zeroLabel t c
    have hDpos (i : ι) : (D i).PosSemidef := (hGpos i).conjTranspose_mul_mul_same V
    have hDsum : ∑ i, D i = 1 := by
      dsimp only [D]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hSum, Matrix.mul_one, hV]
    have hr (i : ι) : 0 ≤ r i ∧ r i ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hc i)).1 ht.le
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hc i)).2 ht.le
      by_cases hi : i = zeroLabel
      · subst i
        simp only [r, splitCoefficient, ite_true]
        constructor
        · exact mul_nonneg ht.le (by linarith)
        · have h := mul_le_mul_of_nonneg_left (show c zeroLabel - 1/2 ≤ c zeroLabel by linarith) ht.le
          linarith
      · simp only [r, splitCoefficient, hi, ite_false]
        constructor <;> linarith
    have hnew : Vᴴ * newEffect (G zeroLabel) t * V = ∑ i, r i • D i :=
      newEffect_compress_eq_split V hV zeroLabel G hSum t c hczero
    obtain ⟨J, hJ, hJtot, hJm⟩ := exists_binary_parent_of_split zeroLabel D r hDpos hDsum hr
    refine ⟨J, hJ, hJtot, ?_⟩
    intro i b
    have hcomp : Vᴴ * E i * V =
        if i = zeroLabel then ∑ j, r j • D j else D i := by
      by_cases hi : i = zeroLabel
      · simp only [E, hi, ite_true, hnew]
      · simp [E, D, hi]
    rw [hJm i b, ← hcomp]
    by_cases hb : b = 1
    · simp [hb, M, binaryMeasurements, E]
    · simp [hb, M, binaryMeasurements, E, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hV]


end Incompressible
