-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Adapted by Codex to keep the two outcome labels explicit.
import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped BigOperators ComplexOrder Matrix

namespace Incompressible

private abbrev BinaryJoint {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (M : ι → Fin 2 → Matrix α α ℂ) : Prop :=
  ∃ J : (ι → Fin 2) → Matrix α α ℂ,
    (∀ a, (J a).PosSemidef) ∧ (∑ a, J a) = 1 ∧
    ∀ i b, (∑ a with a i = b, J a) = M i b

private theorem reindex_binary_joint {α β ι κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : β ≃ α) (f : κ ≃ ι) (M : ι → Fin 2 → Matrix α α ℂ)
    (hM : BinaryJoint M) :
    BinaryJoint (fun i b => (M (f i) b).submatrix e e) := by
  obtain ⟨J, hJpos, hJsum, hJmarg⟩ := hM
  let g := Equiv.arrowCongr f (Equiv.refl (Fin 2))
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hg (a : κ → Fin 2) (i : κ) : g a (f i) = a i := by
    simp [g, Equiv.arrowCongr]
  have hR (A : Matrix α α ℂ) : R A = A.submatrix e e := rfl
  refine ⟨fun a => R (J (g a)), fun a => (hJpos (g a)).submatrix e, ?_, ?_⟩
  · rw [← map_sum]
    change R (∑ a, J (g a)) = 1
    rw [g.sum_comp J, hJsum, map_one]
  · intro i b
    calc
      (∑ a with a i = b, R (J (g a))) =
          ∑ a, if a i = b then R (J (g a)) else 0 :=
        Finset.sum_filter _ _
      _ = ∑ a, if a (f i) = b then R (J a) else 0 := by
        exact Fintype.sum_equiv g _ _ (fun a => by rw [hg])
      _ = R (∑ a with a (f i) = b, J a) := by
        rw [map_sum, Finset.sum_filter]
      _ = (M (f i) b).submatrix e e := by rw [hJmarg, hR]

private theorem compression_submatrix_rows {α : Type*} [Fintype α]
    {d q : ℕ} (e : Fin d ≃ α) (V : Matrix (Fin d) (Fin q) ℂ)
    (A : Matrix α α ℂ) :
    (V.submatrix e.symm id)ᴴ * A * V.submatrix e.symm id =
      Vᴴ * A.submatrix e e * V := by
  have hA : A = (A.submatrix e e).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  calc
    _ = (V.submatrix e.symm id)ᴴ * (A.submatrix e e).submatrix e.symm e.symm *
          V.submatrix e.symm id := congrArg (fun B => (V.submatrix e.symm id)ᴴ * B *
            V.submatrix e.symm id) hA
    _ = _ := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm,
        Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_id_id]

/-- Put the settings and coordinates on finite ordinal types while preserving all
compressions of dimension below the original dimension. -/
theorem reindex_measurement_family {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {d : ℕ}
    (e : Fin d ≃ α)
    (h : ∃ M : ι → Fin 2 → Matrix α α ℂ,
      (∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b) = 1) ∧
      (¬ BinaryJoint M) ∧
      ∀ (q : ℕ) (V : Matrix α (Fin q) ℂ), q < Fintype.card α → Vᴴ * V = 1 →
        BinaryJoint (fun i b => Vᴴ * M i b * V)) :
    ∃ (s : ℕ)
      (M : (i : Fin s) → Fin 2 → Matrix (Fin d) (Fin d) ℂ),
      (∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b) = 1) ∧
      (¬ ∃ J : ((i : Fin s) → Fin 2) → Matrix (Fin d) (Fin d) ℂ,
        ((∀ a, (J a).PosSemidef) ∧ (∑ a, J a) = 1) ∧
        ∀ i b, (∑ a with a i = b, J a) = M i b) ∧
      ∀ (q : ℕ), q < d → ∀ V : Matrix (Fin d) (Fin q) ℂ, Vᴴ * V = 1 →
        ∃ J : ((i : Fin s) → Fin 2) → Matrix (Fin q) (Fin q) ℂ,
          ((∀ a, (J a).PosSemidef) ∧ (∑ a, J a) = 1) ∧
          ∀ i b, (∑ a with a i = b, J a) = Vᴴ * M i b * V := by
  obtain ⟨M, hM, hIncompatible, hCompress⟩ := h
  let s := Fintype.card ι
  let f : Fin s ≃ ι := (Fintype.equivFin ι).symm
  let N (i : Fin s) (b : Fin 2) := (M (f i) b).submatrix e e
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  refine ⟨s, N, ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun b => ((hM (f i)).1 b).submatrix e, ?_⟩
    change (∑ b, R (M (f i) b)) = 1
    rw [← map_sum, (hM (f i)).2, map_one]
  · rintro ⟨J, ⟨hJ, hJsum⟩, hJmarg⟩
    have hN : BinaryJoint N := ⟨J, hJ, hJsum, hJmarg⟩
    have hReindex := reindex_binary_joint e.symm f.symm N hN
    apply hIncompatible
    convert hReindex using 1
    ext i b k l
    simp only [N, Matrix.submatrix_apply, Equiv.apply_symm_apply]
  · intro q hq V hV
    let W := V.submatrix e.symm id
    have hW : Wᴴ * W = 1 := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm,
        Matrix.submatrix_id_id, hV]
    have hd : Fintype.card α = d := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have hq' : q < Fintype.card α := hd.symm ▸ hq
    have hJoint := reindex_binary_joint (Equiv.refl (Fin q)) f
      (fun i b => Wᴴ * M i b * W) (hCompress q W hq' hW)
    have hEq (i : Fin s) (b : Fin 2) :
        (Wᴴ * M (f i) b * W).submatrix (Equiv.refl _) (Equiv.refl _) =
          Vᴴ * N i b * V :=
      compression_submatrix_rows e V (M (f i) b)
    obtain ⟨J, hJ, hJsum, hJmarg⟩ := hJoint
    exact ⟨J, ⟨hJ, hJsum⟩, fun i b => (hJmarg i b).trans (hEq i b)⟩

end Incompressible
