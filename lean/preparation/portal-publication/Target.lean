import Mathlib

open scoped ComplexOrder

def wishpool_target_prop : Prop := by
  classical
  let isPOVM (m : ℕ) (A : Type) [Fintype A]
      (effects : A → Matrix (Fin m) (Fin m) ℂ) : Prop :=
    (∀ a, Matrix.PosSemidef (effects a)) ∧ Finset.univ.sum effects = 1
  let jointlyMeasurable (m : ℕ) (X : Type) [Fintype X] (A : X → Type)
      [∀ x, Fintype (A x)] (M : (x : X) → A x → Matrix (Fin m) (Fin m) ℂ) : Prop :=
    ∃ G : ((x : X) → A x) → Matrix (Fin m) (Fin m) ℂ,
      isPOVM m ((x : X) → A x) G ∧
        ∀ x a,
          (Finset.univ.filter (fun (g : (x : X) → A x) => g x = a)).sum G = M x a
  exact ∀ (d : ℕ), 2 < d →
    ∀ (X : Type) [Fintype X] (A : X → Type) [∀ x, Fintype (A x)],
      Convex ℝ { M : (x : X) → A x → Matrix (Fin d) (Fin d) ℂ |
        (∀ x, isPOVM d (A x) (M x)) ∧
        ¬ jointlyMeasurable d X A M ∧
        ∀ (n : ℕ), 2 ≤ n → n < d →
          ∀ V : Matrix (Fin d) (Fin n) ℂ, Matrix.conjTranspose V * V = 1 →
            jointlyMeasurable n X A (fun x a => Matrix.conjTranspose V * M x a * V) }
