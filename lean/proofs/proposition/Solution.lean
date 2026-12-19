import Target
import BinaryWitness
import Convexity

open Matrix
open scoped BigOperators ComplexOrder Matrix

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  obtain ⟨s,M,hM,hIncompatible,hCompress⟩ := exists_binary_incompressible (d:=3) (by omega)
  let S : Set (BinaryFamily s 3) := { N |
    (∀ i, (∀ b, (N i b).PosSemidef) ∧ (∑ b,N i b)=1) ∧
    ¬ binaryJM N ∧ ∀ (q : ℕ), 2≤q → q<3 →
      ∀ V : Matrix (Fin 3) (Fin q) ℂ, Vᴴ*V=1 →
        binaryJM (fun i b => Vᴴ*N i b*V) }
  have hconv : Convex ℝ S := by
    have hh := h 3 (by omega) (Fin s) (fun _ => Fin 2)
    convert hh using 1
    ext N
    simp only [S, Set.mem_ofPred_eq, binaryJM]
    have hF : @Pi.instFintype (Fin s) (fun _ => Fin 2) (fun a b => Classical.propDecidable (a=b)) (Fin.fintype s) (fun _ => Fin.fintype 2) =
        @Pi.instFintype (Fin s) (fun _ => Fin 2) (instDecidableEqFin s) (Fin.fintype s) (fun _ => Fin.fintype 2) := Subsingleton.elim _ _
    rw [hF]
  have h₁ : M∈S := ⟨hM,hIncompatible,fun q _ hq V hV => hCompress q hq V hV⟩
  have h₂ : flipFamily M∈S := by
    refine ⟨binaryPOVM_flip M hM,?_,?_⟩
    · intro hj
      have hh := binaryJM_flip _ hj
      rw [flipFamily_twice] at hh
      exact hIncompatible hh
    · intro q _ hq V hV
      exact binaryJM_flip _ (hCompress q hq V hV)
  have hm := hconv h₁ h₂ (a:= (1/2:ℝ)) (b:= (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [mean_flip M hM] at hm
  exact hm.2.1 (uniform_compatible s 3)
