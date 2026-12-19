import Mathlib

open Matrix
open scoped BigOperators ComplexOrder Matrix

noncomputable section

abbrev BinaryFamily (s d : ℕ) := Fin s → Fin 2 → Matrix (Fin d) (Fin d) ℂ

def binaryJM {s d : ℕ} (M : BinaryFamily s d) : Prop :=
  ∃ G : (Fin s → Fin 2) → Matrix (Fin d) (Fin d) ℂ,
    ((∀ a, (G a).PosSemidef) ∧ (∑ a, G a)=1) ∧
      ∀ i b, (∑ a with a i=b, G a)=M i b

def flipBit : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

def flipFamily {s d : ℕ} (M : BinaryFamily s d) : BinaryFamily s d := fun i b => M i (flipBit b)

def flipAssignments (s : ℕ) : (Fin s → Fin 2) ≃ (Fin s → Fin 2) :=
  Equiv.piCongrRight (fun _ => flipBit)

lemma flip_twice (b : Fin 2) : flipBit (flipBit b)=b := by fin_cases b <;> decide

lemma binaryJM_flip {s d : ℕ} (M : BinaryFamily s d) (hM : binaryJM M) : binaryJM (flipFamily M) := by
  classical
  obtain ⟨G,⟨hG,hSum⟩,hm⟩ := hM
  let e := flipAssignments s
  refine ⟨fun a=> G (e a),⟨fun a=> hG _,?_⟩,?_⟩
  · rw [e.sum_comp G,hSum]
  · intro i b
    rw [Finset.sum_filter]
    calc
      (∑ a, if a i=b then G (e a) else 0) = ∑ a, if a i=flipBit b then G a else 0 := by
        apply Fintype.sum_equiv e
        intro a
        have hh : e a i=flipBit b ↔ a i=b := flipBit.injective.eq_iff
        simp only [hh]
      _ = M i (flipBit b) := by rw [← Finset.sum_filter,hm]

lemma binaryPOVM_flip {s d : ℕ} (M : BinaryFamily s d)
    (hM : ∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b)=1) :
    ∀ i, (∀ b, (flipFamily M i b).PosSemidef) ∧ (∑ b, flipFamily M i b)=1 := by
  intro i
  exact ⟨fun b => (hM i).1 _,by unfold flipFamily; rw [flipBit.sum_comp, (hM i).2]⟩

lemma flipFamily_twice {s d : ℕ} (M : BinaryFamily s d) : flipFamily (flipFamily M)=M := by
  funext i b
  exact congrArg (M i) (flip_twice b)

lemma mean_flip {s d : ℕ} (M : BinaryFamily s d)
    (hM : ∀ i, (∀ b, (M i b).PosSemidef) ∧ (∑ b, M i b)=1) :
    (1/2:ℝ) • M + (1/2:ℝ) • flipFamily M = fun _ _ => (1/2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  funext i b
  change (1/2:ℝ) • M i b + (1/2:ℝ) • M i (flipBit b) = _
  rw [← smul_add]
  congr 1
  have h := (hM i).2
  rw [Fin.sum_univ_two] at h
  fin_cases b
  · change M i 0 + M i 1 = 1
    exact h
  · change M i 1 + M i 0 = 1
    rw [add_comm]
    exact h

lemma uniform_compatible (s d : ℕ) : binaryJM (fun _ _ => (1/2:ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) : BinaryFamily s d) := by
  classical
  let H : Matrix (Fin d) (Fin d) ℂ := (1/2:ℝ) • 1
  have hH : H.PosSemidef := Matrix.PosSemidef.smul Matrix.PosSemidef.one (by norm_num)
  let c (b : Fin 2) : Fin s → Fin 2 := fun _ => b
  let G (a : Fin s → Fin 2) := (if a=c 0 then H else 0) + (if a=c 1 then H else 0)
  refine ⟨G,⟨fun a => Matrix.PosSemidef.add (by split_ifs <;> first | exact hH | exact Matrix.PosSemidef.zero) (by split_ifs <;> first | exact hH | exact Matrix.PosSemidef.zero),?_⟩,?_⟩
  · simp only [G,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    dsimp [H]
    rw [← add_smul]
    norm_num
  · intro i b
    change (∑ a with a i=b, G a)=H
    simp only [G,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,c]
    fin_cases b <;> simp
