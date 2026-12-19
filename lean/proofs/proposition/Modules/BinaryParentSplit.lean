-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open scoped BigOperators ComplexOrder

namespace Incompressible

private def splitAnswer {ι : Type*} [DecidableEq ι]
    (distinguished : ι) (p : ι × Fin 2) (j : ι) : Fin 2 :=
  if j = distinguished then p.2 else if p.1 = j then 1 else 0

private noncomputable def splitEffect {ι κ : Type*} (G : ι → Matrix κ κ ℂ)
    (r : ι → ℝ) (p : ι × Fin 2) : Matrix κ κ ℂ :=
  (if p.2 = 1 then r p.1 else 1 - r p.1) • G p.1

private theorem sum_splitEffect {ι κ : Type*}
    (G : ι → Matrix κ κ ℂ) (r : ι → ℝ) (i : ι) :
    (∑ b : Fin 2, splitEffect G r (i, b)) = G i := by
  rw [Fin.sum_univ_two]
  simp only [splitEffect, Fin.zero_ne_one, ite_false, ite_true]
  rw [← add_smul, sub_add_cancel, one_smul]

private theorem sum_pushForward_filter {ι α β M : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [DecidableEq β] [AddCommMonoid M]
    (f : ι → α) (g : α → β) (B : ι → M) (b : β) :
    (∑ a with g a = b, ∑ i with f i = a, B i) = ∑ i with g (f i) = b, B i := by
  classical
  simp only [Finset.sum_filter]
  rw [← Finset.sum_filter, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- A single stochastic split of a POVM yields a joint parent for its distinguished
binary postprocessing and the binary coarse grainings of every other label. -/
theorem exists_binary_parent_of_split {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (distinguished : ι) (G : ι → Matrix κ κ ℂ) (r : ι → ℝ)
    (hG : ∀ i, (G i).PosSemidef) (hSum : ∑ i, G i = 1)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) :
    ∃ J : (ι → Fin 2) → Matrix κ κ ℂ,
      (∀ a, (J a).PosSemidef) ∧
      (∑ a, J a) = 1 ∧
      ∀ j b, (∑ a with a j = b, J a) =
        if b = 1 then
          (if j = distinguished then ∑ i, r i • G i else G j)
        else 1 - (if j = distinguished then ∑ i, r i • G i else G j) := by
  classical
  let A := splitAnswer distinguished
  let B := splitEffect G r
  let J : (ι → Fin 2) → Matrix κ κ ℂ := fun a => ∑ p with A p = a, B p
  have hB (p : ι × Fin 2) : (B p).PosSemidef := by
    apply (hG p.1).smul
    by_cases h : p.2 = 1
    · simpa [h] using (hr p.1).1
    · simpa [h] using sub_nonneg.mpr (hr p.1).2
  have hTotal : ∑ a, J a = 1 := by
    dsimp only [J]
    rw [Finset.sum_fiberwise]
    rw [Fintype.sum_prod_type]
    simp only [B, sum_splitEffect, hSum]
  let E (j : ι) : Matrix κ κ ℂ :=
    if j = distinguished then ∑ i, r i • G i else G j
  have hOne (j : ι) : (∑ a with a j = 1, J a) = E j := by
    change (∑ a with a j = 1, ∑ p with A p = a, B p) = E j
    rw [sum_pushForward_filter A (fun a => a j) B 1]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    by_cases hj : j = distinguished
    · subst j
      simp only [E, ite_true, A, splitAnswer]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp [B, splitEffect]
    · simp only [E, A, splitAnswer, hj, ite_false]
      rw [Finset.sum_eq_single j]
      · simpa only [eq_self, ite_true, B] using sum_splitEffect G r j
      · intro i _ hij
        simp [hij]
      · simp
  refine ⟨J, fun a => Matrix.posSemidef_sum _ fun p _ => hB p, hTotal, ?_⟩
  intro j b
  change (∑ a with a j = b, J a) = if b = 1 then E j else 1 - E j
  fin_cases b
  · have hPartition :
        (∑ a with a j = 0, J a) + (∑ a with a j = 1, J a) = ∑ a, J a := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      generalize a j = c
      fin_cases c <;> simp
    rw [hOne, hTotal] at hPartition
    exact eq_sub_of_add_eq hPartition
  · simpa using hOne j

end Incompressible
