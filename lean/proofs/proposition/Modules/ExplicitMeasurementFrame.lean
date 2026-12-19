-- Source: loning and participating agents, Lean4Human 1B73, accepted PR 3.
-- https://github.com/lean4human/L4H-20261212-005918-1B73-IncompressibleMeasurementIncompatibilityInEveryDimension/tree/7beb647189761e3339353d08f8d81a1fafa24bf7/lean/proofs/proposition
-- CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
-- Unmodified proof body.
import Mathlib

open Matrix
open scoped BigOperators Matrix ComplexOrder

namespace Incompressible

namespace ExplicitFrame

abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

abbrev TailLabel (m : ℕ) := Fin m ⊕ (Pair m × Fin 4)

abbrev Label (m : ℕ) := TailLabel m × Fin 4

abbrev Coordinate (m : ℕ) := Option (Fin m)

private noncomputable def phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private theorem phase_norm (z : Fin 4) : star (phase z) * phase z = 1 := by
  fin_cases z <;> simp [phase]

private theorem mul_phase_star (z : Fin 4) : phase z * star (phase z) = 1 := by
  rw [mul_comm, phase_norm]

private theorem sum_phase : ∑ z : Fin 4, phase z = 0 := by
  rw [Fin.sum_univ_four]
  simp [phase]

private theorem sum_star_phase : ∑ z : Fin 4, star (phase z) = 0 := by
  rw [← star_sum, sum_phase, star_zero]

private noncomputable def tail {m : ℕ} : TailLabel m → Fin m → ℂ
  | .inl j => fun x => if x = j then 1 else 0
  | .inr (p, z) => fun x =>
      (if x = p.val.1 then 3 / 5 else 0) +
        (if x = p.val.2 then (4 / 5) * phase z else 0)

private theorem tail_norm {m : ℕ} (t : TailLabel m) :
    ∑ x, star (tail t x) * tail t x = 1 := by
  classical
  rcases t with j | ⟨p, z⟩
  · simp [tail]
  · obtain ⟨⟨j, k⟩, hjk⟩ := p
    have hpoint (x : Fin m) :
        star (tail (.inr (⟨(j, k), hjk⟩, z)) x) * tail (.inr (⟨(j, k), hjk⟩, z)) x =
          (if x = j then (9 / 25 : ℂ) else 0) + (if x = k then 16 / 25 else 0) := by
      by_cases hxj : x = j
      · subst x
        norm_num [tail, hjk]
      · by_cases hxk : x = k
        · subst x
          simp only [tail, hxj, ite_false, ite_true, zero_add, star_mul, star_div₀, star_ofNat]
          rw [show star (phase z) * (4 / 5 : ℂ) * (4 / 5 * phase z) =
            (4 / 5)^2 * (star (phase z) * phase z) by ring, phase_norm]
          norm_num
        · simp [tail, hxj, hxk]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib]
    norm_num

noncomputable def vector {m : ℕ} (a : ℝ) (p : Label m) : Coordinate m → ℂ
  | .none => a
  | .some x => phase p.2 * tail p.1 x

noncomputable def outer {m : ℕ} (v : Coordinate m → ℂ) :
    Matrix (Coordinate m) (Coordinate m) ℂ := vecMulVec v (star v)

noncomputable def center {m : ℕ} : Coordinate m → ℂ
  | .none => 1
  | .some _ => 0

noncomputable def witness {m : ℕ} (a : ℝ) : Matrix (Coordinate m) (Coordinate m) ℂ :=
  diagonal (fun x => match x with
    | .none => -1
    | .some _ => (a : ℂ)^2)

noncomputable def witnessInverse {m : ℕ} (a : ℝ) : Matrix (Coordinate m) (Coordinate m) ℂ :=
  diagonal (fun x => match x with
    | .none => -1
    | .some _ => ((a : ℂ)^2)⁻¹)

theorem witness_isHermitian {m : ℕ} (a : ℝ) : (witness (m := m) a).IsHermitian := by
  rw [Matrix.IsHermitian, witness, diagonal_conjTranspose]
  congr 1
  funext x
  cases x <;> simp

theorem witnessInverse_isHermitian {m : ℕ} (a : ℝ) :
    (witnessInverse (m := m) a).IsHermitian := by
  rw [Matrix.IsHermitian, witnessInverse, diagonal_conjTranspose]
  congr 1
  funext x
  cases x <;> simp

theorem witness_mul_inverse {m : ℕ} {a : ℝ} (ha : a ≠ 0) :
    witness (m := m) a * witnessInverse a = 1 := by
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [witness, witnessInverse, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases x <;> simp [h]

theorem inverse_mul_witness {m : ℕ} {a : ℝ} (ha : a ≠ 0) :
    witnessInverse (m := m) a * witness a = 1 := by
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [witness, witnessInverse, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  cases x <;> simp [h]

theorem outer_posSemidef {m : ℕ} (v : Coordinate m → ℂ) : (outer v).PosSemidef :=
  posSemidef_vecMulVec_self_star v

theorem trace_witness_outer {m : ℕ} (a : ℝ) (p : Label m) :
    (witness a * outer (vector a p)).trace = 0 := by
  simp only [witness, outer, Matrix.trace, Fintype.sum_option, Matrix.diag_apply, diagonal_mul, vecMulVec_apply,
    Pi.star_apply, vector, star_mul, neg_one_mul]
  rw [show star (a : ℂ) = a by simp]
  have h (x : Fin m) :
      (a : ℂ)^2 * (phase p.2 * tail p.1 x * (star (tail p.1 x) * star (phase p.2))) =
      (a : ℂ)^2 * (star (tail p.1 x) * tail p.1 x) := by
    calc
      _ = ((a : ℂ)^2 * (star (tail p.1 x) * tail p.1 x)) *
          (phase p.2 * star (phase p.2)) := by ring
      _ = _ := by rw [mul_phase_star, mul_one]
  simp_rw [h]
  rw [← Finset.mul_sum, tail_norm]
  ring

theorem trace_witness_center {m : ℕ} (a : ℝ) :
    (witness a * outer (center (m := m))).trace = -1 := by
  simp [witness, outer, center, Matrix.trace, diagonal_mul, Fintype.sum_option, vecMulVec_apply]


private theorem sum_first {m : ℕ} (x : Fin m) (c : ℂ) :
    (∑ p : Pair m, if x = p.val.1 then c else 0) = ((m : ℂ) - 1) * c := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin m × Fin m => p.1 ≠ p.2)
    (fun p => if x = p.1 then c else (0 : ℂ))
  have hcomp :
      (∑ p : {p : Fin m × Fin m // ¬ p.1 ≠ p.2}, if x = p.val.1 then c else 0) = c := by
    let e : {p : Fin m × Fin m // ¬ p.1 ≠ p.2} ≃ Fin m :=
      { toFun := fun p => p.val.1
        invFun := fun j => ⟨(j, j), by simp⟩
        left_inv := by
          rintro ⟨⟨j, k⟩, h⟩
          have hjk : j = k := not_ne_iff.mp h
          subst k
          rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑ j : Fin m, if x = j then c else 0 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = c := by simp
  rw [hcomp, Fintype.sum_prod_type_right] at h
  have hr : (∑ i : Fin m, ∑ j : Fin m, if x = j then c else (0 : ℂ)) =
      (m : ℂ) * c := by
    simp [nsmul_eq_mul]
  rw [hr] at h
  rw [sub_mul, one_mul, ← h, add_sub_cancel_right]

private theorem sum_second {m : ℕ} (x : Fin m) (c : ℂ) :
    (∑ p : Pair m, if x = p.val.2 then c else 0) = ((m : ℂ) - 1) * c := by
  let e : Pair m ≃ Pair m :=
    { toFun := fun p => ⟨p.val.swap, Ne.symm p.property⟩
      invFun := fun p => ⟨p.val.swap, Ne.symm p.property⟩
      left_inv := fun p => by cases p; rfl
      right_inv := fun p => by cases p; rfl }
  calc
    _ = ∑ p : Pair m, if x = p.val.1 then c else 0 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := sum_first x c

private theorem sum_pair_phase {m : ℕ} (p : Pair m) (x y : Fin m) :
    (∑ z : Fin 4, tail (.inr (p,z)) x * star (tail (.inr (p,z)) y)) =
      (if x = p.val.1 ∧ y = p.val.1 then (36/25 : ℂ) else 0) +
        if x = p.val.2 ∧ y = p.val.2 then (64/25 : ℂ) else 0 := by
  obtain ⟨⟨j, k⟩, hjk⟩ := p
  by_cases hxj : x = j
  · subst x
    by_cases hyj : y = j
    · subst y
      norm_num [tail, hjk, Fin.sum_univ_four]
    · by_cases hyk : y = k
      · subst y
        simp [tail, hjk, hyj, ← Finset.mul_sum]
        exact sum_star_phase
      · simp [tail, hjk, hyj, hyk]
  · by_cases hxk : x = k
    · subst x
      by_cases hyj : y = j
      · subst y
        simp [tail, hjk, hxj, ← Finset.sum_mul, ← Finset.mul_sum, sum_phase]
      · by_cases hyk : y = k
        · subst y
          simp only [tail, hxj, ite_false, ite_true, zero_add, star_mul, star_div₀,
            star_ofNat, and_self]
          have hh (z : Fin 4) :
              4 / 5 * phase z * (star (phase z) * (4 / 5)) = (16 / 25 : ℂ) := by
            calc
              _ = (4 / 5)^2 * (phase z * star (phase z)) := by ring
              _ = _ := by rw [mul_phase_star]; norm_num
          simp_rw [hh]
          norm_num
        · simp [tail, hxj, hyj, hyk]
    · simp [tail, hxj, hxk]

private theorem sum_tail {m : ℕ} (x y : Fin m) :
    (∑ t : TailLabel m, tail t x * star (tail t y)) =
      if x = y then 4 * (m : ℂ) - 3 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [sum_pair_phase]
  rw [Finset.sum_add_distrib]
  by_cases hxy : x = y
  · subst y
    simp only [tail, ite_true, and_self]
    have hs : (∑ j : Fin m,
        (if x = j then (1 : ℂ) else 0) * star (if x = j then 1 else 0)) = 1 := by
      simp +contextual
    rw [hs, sum_first, sum_second]
    ring
  · have h₁ (p : Pair m) : ¬ (x = p.val.1 ∧ y = p.val.1) :=
      fun h => hxy (h.1.trans h.2.symm)
    have h₂ (p : Pair m) : ¬ (x = p.val.2 ∧ y = p.val.2) :=
      fun h => hxy (h.1.trans h.2.symm)
    simp only [tail, hxy, h₁, h₂, ite_false, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single x]
    · simp [Ne.symm hxy]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

private noncomputable def weightedOuter {m : ℕ} (r : ℝ) (v : Coordinate m → ℂ) :=
  r • outer v

private theorem sum_phase_outer {m : ℕ} (a : ℝ) (t : TailLabel m) (x y : Coordinate m) :
    (∑ z : Fin 4, outer (vector a (t,z)) x y) =
      match x, y with
      | none, none => 4*(a : ℂ)^2
      | some i, some j => 4*(tail t i * star (tail t j))
      | _, _ => 0 := by
  cases x <;> cases y
  · simp [outer, vecMulVec_apply, vector, pow_two]
  · rename_i j
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply, star_mul, ← mul_assoc,
      ← Finset.mul_sum, sum_star_phase, mul_zero]
  · rename_i i
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply, ← Finset.sum_mul,
      sum_phase, zero_mul]
  · rename_i i j
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply, star_mul]
    have hh (z : Fin 4) :
        phase z * tail t i * (star (tail t j) * star (phase z)) = tail t i * star (tail t j) := by
      calc
        _ = (tail t i * star (tail t j)) * (phase z * star (phase z)) := by ring
        _ = _ := by rw [mul_phase_star, mul_one]
    simp_rw [hh]
    simp

noncomputable def weight (m : ℕ) : ℝ := 1 / (4 * (4 * (m : ℝ) - 3))

noncomputable def centerWeight (m : ℕ) (a : ℝ) : ℝ :=
  1 - (Fintype.card (TailLabel m) : ℝ) * 4 * weight m * a^2

noncomputable def effect {m : ℕ} (a : ℝ) : Option (Label m) → Matrix (Coordinate m) (Coordinate m) ℂ
  | none => weightedOuter (centerWeight m a) center
  | some p => weightedOuter (weight m) (vector a p)

theorem trace_witness_effect {m : ℕ} (a : ℝ) (i : Option (Label m)) :
    (witness a * effect a i).trace =
      if i = none then -(centerWeight m a : ℂ) else 0 := by
  cases i with
  | none =>
      change (witness a * ((centerWeight m a : ℂ) • outer center)).trace = _
      simp [trace_smul, trace_witness_center]
  | some p =>
      change (witness a * ((weight m : ℂ) • outer (vector a p))).trace = _
      simp [trace_smul, trace_witness_outer]

theorem weight_pos {m : ℕ} (hm : 0 < m) : 0 < weight m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold weight
  exact one_div_pos.mpr (by linarith)

theorem effect_posSemidef {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ centerWeight m a) :
    ∀ i : Option (Label m), (effect a i).PosSemidef := by
  intro i
  cases i with
  | none => exact (outer_posSemidef center).smul ha
  | some p => exact (outer_posSemidef (vector a p)).smul (weight_pos hm).le

theorem sum_effect {m : ℕ} (hm : 0 < m) (a : ℝ) : (∑ i, effect (m := m) a i) = 1 := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn : (4 * (m : ℂ) - 3) ≠ 0 := by
    exact_mod_cast (show 4 * (m : ℝ) - 3 ≠ 0 by linarith)
  ext x y
  simp only [Matrix.sum_apply, Fintype.sum_option, effect, weightedOuter, Matrix.smul_apply]
  change (centerWeight m a : ℂ) * outer center x y +
    (∑ p : Label m, (weight m : ℂ) * outer (vector a p) x y) = _
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp_rw [sum_phase_outer]
  cases x <;> cases y
  · simp [outer, center, vecMulVec_apply, centerWeight, nsmul_eq_mul]
    ring
  · simp [outer, center, vecMulVec_apply]
  · simp [outer, center, vecMulVec_apply]
  · rename_i i j
    simp only [outer, center, vecMulVec_apply, Pi.star_apply, star_zero, mul_zero,
      zero_add, ← Finset.mul_sum, sum_tail, Matrix.one_apply, Option.some.injEq]
    by_cases h : i = j
    · simp only [h, ite_true, weight, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      field_simp
    · simp [h]


theorem exists_amplitude {m : ℕ} (hm : 0 < m) :
    ∃ a : ℝ, 0 < a ∧ 0 < centerWeight m a ∧ centerWeight m a < 1 := by
  have hcard : 0 < (Fintype.card (TailLabel m) : ℝ) := by
    have : Nonempty (TailLabel m) := ⟨.inl ⟨0, hm⟩⟩
    exact_mod_cast Fintype.card_pos (α := TailLabel m)
  let q := (Fintype.card (TailLabel m) : ℝ) * 4 * weight m
  have hq : 0 < q := mul_pos (by positivity) (weight_pos hm)
  have hdenom : 0 < 1 + q := by positivity
  refine ⟨1 / (1 + q), one_div_pos.mpr hdenom, ?_, ?_⟩
  · change 0 < 1 - q * (1 / (1 + q))^2
    rw [sub_pos, div_pow, one_pow, mul_one_div]
    exact (div_lt_one (pow_pos hdenom _)).2 (by nlinarith)
  · change 1 - q * (1 / (1 + q))^2 < 1
    exact sub_lt_self _ (by positivity)

private theorem phase_ne_zero (z : Fin 4) : phase z ≠ 0 := by
  intro hz
  have hn := phase_norm z
  simp [hz] at hn

private theorem phase_injective : Function.Injective phase := by
  intro z z' h
  fin_cases z <;> fin_cases z' <;> norm_num [phase, Complex.ext_iff] at *

private def tailCode {m : ℕ} (t : TailLabel m) (x : Fin m) : ℕ :=
  match t with
  | .inl j => if x = j then 25 else 0
  | .inr (p, _) => if x = p.val.1 then 9 else if x = p.val.2 then 16 else 0

private theorem vector_tailCode {m : ℕ} (a : ℝ) (p : Label m) (x : Fin m) :
    25 * (star (vector a p (.some x)) * vector a p (.some x)) =
      (tailCode p.1 x : ℂ) := by
  obtain ⟨t, z⟩ := p
  have h : star (phase z * tail t x) * (phase z * tail t x) =
      star (tail t x) * tail t x := by
    calc
      _ = (star (tail t x) * tail t x) * (star (phase z) * phase z) := by
        rw [star_mul]
        ring
      _ = _ := by rw [phase_norm, mul_one]
  simp only [vector, h]
  rcases t with j | ⟨⟨⟨j, k⟩, hjk⟩, u⟩
  · by_cases h : x = j <;> simp [tail, tailCode, h]
  · by_cases hxj : x = j
    · subst x
      norm_num [tail, tailCode, hjk]
    · by_cases hxk : x = k
      · subst x
        simp only [tail, tailCode, hxj, ite_false, ite_true, zero_add, star_mul, star_div₀,
          star_ofNat, Nat.cast_ofNat]
        rw [show star (phase u) * (4 / 5 : ℂ) * (4 / 5 * phase u) =
          (4 / 5)^2 * (star (phase u) * phase u) by ring, phase_norm]
        norm_num
      · simp [tail, tailCode, hxj, hxk]

theorem vector_injective {m : ℕ} (a : ℝ) : Function.Injective (@vector m a) := by
  rintro ⟨t,z⟩ ⟨t',z'⟩ h
  have hcode (x : Fin m) : tailCode t x = tailCode t' x := by
    exact_mod_cast (vector_tailCode a (t,z) x).symm.trans
      (h ▸ vector_tailCode a (t',z') x)
  have happ (x : Fin m) : phase z * tail t x = phase z' * tail t' x :=
    congrFun h (.some x)
  rcases t with j | ⟨⟨⟨j,k⟩, hjk⟩,u⟩ <;> rcases t' with j' | ⟨⟨⟨j',k'⟩, hjk'⟩,u'⟩
  · have he : j = j' := by simpa [tailCode] using hcode j
    subst j'
    have hz : z = z' := phase_injective (by simpa [tail] using happ j)
    subst z'
    rfl
  · have hh := hcode j
    simp only [tailCode, ite_true] at hh
    split_ifs at hh <;> contradiction
  · have hh := hcode j'
    simp only [tailCode, ite_true] at hh
    split_ifs at hh <;> contradiction
  · have he₁ : j = j' := by
      have hh := hcode j
      simp only [tailCode, ite_true] at hh
      split_ifs at hh with he <;> first | exact he | contradiction
    subst j'
    have he₂ : k = k' := by
      have hh := hcode k
      simp only [tailCode, Ne.symm hjk, ite_false, ite_true] at hh
      split_ifs at hh with he
      exact he
    subst k'
    have hz : z = z' := by
      apply phase_injective
      exact mul_right_cancel₀ (show (3 / 5 : ℂ) ≠ 0 by norm_num)
        (by simpa [tail, hjk] using happ j)
    subst z'
    have hu : u = u' := by
      apply phase_injective
      have hh := mul_left_cancel₀ (phase_ne_zero z) (show
          phase z * ((4/5 : ℂ) * phase u) = phase z * ((4/5 : ℂ) * phase u') by
        simpa [tail, Ne.symm hjk] using happ k)
      exact mul_left_cancel₀ (show (4/5 : ℂ) ≠ 0 by norm_num) hh
    subst u'
    rfl

theorem vector_tail_nonzero {m : ℕ} (a : ℝ) (p : Label m) :
    ∃ x : Fin m, vector a p (.some x) ≠ 0 := by
  obtain ⟨t,z⟩ := p
  rcases t with j | ⟨⟨⟨j,k⟩, hjk⟩,u⟩
  · exact ⟨j, by simpa [vector, tail] using phase_ne_zero z⟩
  · refine ⟨j, ?_⟩
    simpa [vector, tail, hjk] using
      mul_ne_zero (phase_ne_zero z) (show (3/5 : ℂ) ≠ 0 by norm_num)

theorem outer_eq_smul_iff {m : ℕ} {a : ℝ} (ha : a ≠ 0) (p q : Label m) (r : ℂ)
    (h : outer (vector a p) = r • outer (vector a q)) : p = q := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hr : r = 1 := by
    have hh := congrFun (congrFun h none) none
    change outer (vector a p) none none = (r • outer (vector a q)) none none at hh
    have hmul : 1 * ((a : ℂ) * a) = r * ((a : ℂ) * a) := by
      simpa [outer, vecMulVec_apply, vector, Matrix.smul_apply] using hh
    exact (mul_right_cancel₀ (mul_ne_zero ha' ha') hmul).symm
  rw [hr, one_smul] at h
  apply vector_injective a
  funext x
  have hx := congrFun (congrFun h x) none
  change outer (vector a p) x none = outer (vector a q) x none at hx
  rw [outer, outer, vecMulVec_apply, vecMulVec_apply, Pi.star_apply, Pi.star_apply,
    vector, vector, show star (a : ℂ) = a by simp] at hx
  exact mul_right_cancel₀ ha' hx


private abbrev FrameMatrix (m : ℕ) := Matrix (Coordinate m) (Coordinate m) ℂ

private def unit {m : ℕ} (i j : Coordinate m) : FrameMatrix m := Matrix.single i j 1

private noncomputable def complexSpan {m : ℕ} (a : ℝ) : Submodule ℂ (FrameMatrix m) :=
  Submodule.span ℂ (Set.range fun p : Label m => outer (vector a p))

private theorem outer_mem_span {m : ℕ} (a : ℝ) (p : Label m) :
    outer (vector a p) ∈ complexSpan a :=
  Submodule.subset_span ⟨p, rfl⟩

private theorem span_adjoint {m : ℕ} (a : ℝ) {X : FrameMatrix m}
    (hX : X ∈ complexSpan a) : Xᴴ ∈ complexSpan a := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hX
  rw [← hc, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul, fun p : Label m =>
    (outer_posSemidef (vector a p)).isHermitian.eq]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (outer_mem_span a p)

private theorem adjoint_unit {m : ℕ} (i j : Coordinate m) :
    (unit i j)ᴴ = unit j i := by
  ext x y
  by_cases hx : j = x <;> by_cases hy : i = y <;>
    simp [unit, hx, hy]

private theorem phase_square_sum : ∑ z : Fin 4, phase z * phase z = 0 := by
  rw [Fin.sum_univ_four]
  simp [phase]

private theorem sum_phase_weighted_outer {m : ℕ} (a : ℝ) (t : TailLabel m)
    (x y : Coordinate m) :
    (∑ z : Fin 4, phase z * outer (vector a (t,z)) x y) =
      match x, y with
      | none, some j => 4 * ((a : ℂ) * star (tail t j))
      | _, _ => 0 := by
  cases x <;> cases y
  · simp only [outer, vecMulVec_apply, vector, Pi.star_apply, ← Finset.sum_mul,
      sum_phase, zero_mul]
  · rename_i j
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply, star_mul]
    have hh (z : Fin 4) :
        phase z * ((a : ℂ) * (star (tail t j) * star (phase z))) =
          (a : ℂ) * star (tail t j) := by
      calc
        _ = ((a : ℂ) * star (tail t j)) * (phase z * star (phase z)) := by ring
        _ = _ := by rw [mul_phase_star, mul_one]
    simp_rw [hh]
    simp
  · rename_i i
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply]
    have hh (z : Fin 4) :
        phase z * (phase z * tail t i * star (a : ℂ)) =
          (phase z * phase z) * (tail t i * star (a : ℂ)) := by ring
    simp_rw [hh]
    rw [← Finset.sum_mul, phase_square_sum, zero_mul]
  · rename_i i j
    simp only [outer, vecMulVec_apply, vector, Pi.star_apply, star_mul]
    have hh (z : Fin 4) :
        phase z * (phase z * tail t i * (star (tail t j) * star (phase z))) =
        phase z * (tail t i * star (tail t j)) := by
      calc
        _ = (phase z * (tail t i * star (tail t j))) *
            (phase z * star (phase z)) := by ring
        _ = _ := by rw [mul_phase_star, mul_one]
    simp_rw [hh]
    rw [← Finset.sum_mul, sum_phase, zero_mul]

private theorem cross_unit_mem_span {m : ℕ} {a : ℝ} (ha : a ≠ 0) (j : Fin m) :
    unit none (some j) ∈ complexSpan a := by
  have ha' : (4 * (a : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha)
  have h :
      (∑ z : Fin 4, phase z • outer (vector a (.inl j,z))) =
        (4 * (a : ℂ)) • unit none (some j) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_phase_weighted_outer]
    cases x <;> cases y <;> simp [tail, unit, Matrix.single_apply, eq_comm]
  have hmem : (∑ z : Fin 4, phase z • outer (vector a (.inl j,z))) ∈ complexSpan a :=
    Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (outer_mem_span a (.inl j,z))
  rw [h] at hmem
  exact (Submodule.smul_mem_iff _ ha').mp hmem

private noncomputable def averageOuter {m : ℕ} (a : ℝ) (t : TailLabel m) : FrameMatrix m :=
    (1/4 : ℂ) • ∑ z : Fin 4, outer (vector a (t,z))

private theorem average_mem_span {m : ℕ} (a : ℝ) (t : TailLabel m) :
    averageOuter a t ∈ complexSpan a :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun z _ => outer_mem_span a (t,z))

private theorem average_apply {m : ℕ} (a : ℝ) (t : TailLabel m) (x y : Coordinate m) :
    averageOuter a t x y =
      match x, y with
      | none, none => (a : ℂ)^2
      | some i, some j => tail t i * star (tail t j)
      | _, _ => 0 := by
  simp only [averageOuter, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, sum_phase_outer]
  cases x <;> cases y <;> ring

private theorem average_single {m : ℕ} (a : ℝ) (j : Fin m) :
    averageOuter a (.inl j) =
      unit (some j) (some j) + (a : ℂ)^2 • unit none none := by
  ext x y
  rw [average_apply]
  cases x <;> cases y
  · simp [unit]
  · simp [unit]
  · simp [unit]
  · rename_i x y
    by_cases hx : x = j <;> by_cases hy : y = j <;>
      simp [tail, unit, hx, hy, Ne.symm]

private theorem pair_weighted {m : ℕ} {j k : Fin m} (hjk : j ≠ k) (a : ℝ) :
    (∑ z : Fin 4, phase z • averageOuter a (.inr (⟨(j,k), hjk⟩, z))) =
      (48/25 : ℂ) • unit (some j) (some k) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, average_apply]
  cases x <;> cases y
  · simp [← Finset.sum_mul, sum_phase, unit]
  · simp [unit]
  · simp [unit]
  · rename_i x y
    let A : Fin m → ℂ := fun l => if l = j then 3/5 else 0
    let B : Fin m → ℂ := fun l => if l = k then 4/5 else 0
    have hA : star (A y) = A y := by
      by_cases h : y = j <;> simp [A, h, star_div₀, star_ofNat]
    have hB : star (B y) = B y := by
      by_cases h : y = k <;> simp [B, h, star_div₀, star_ofNat]
    have htail (z : Fin 4) (l : Fin m) :
        tail (.inr (⟨(j,k), hjk⟩, z)) l = A l + B l * phase z := by
      simp only [tail, A, B]
      split_ifs <;> simp
    simp_rw [htail, star_add, star_mul, hA, hB]
    have hh (z : Fin 4) :
        phase z * ((A x + B x * phase z) * (A y + star (phase z) * B y)) =
          phase z * (A x * A y + B x * B y) +
            (phase z * phase z) * (B x * A y) + A x * B y := by
      calc
        _ = phase z * (A x * A y) + (phase z * phase z) * (B x * A y) +
            (phase z * star (phase z)) * (A x * B y + phase z * (B x * B y)) := by ring
        _ = _ := by rw [mul_phase_star, one_mul]; ring
    simp_rw [hh]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, sum_phase, phase_square_sum]
    simp only [zero_mul, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, unit, Matrix.single_apply, Option.some.injEq]
    by_cases hx : x = j <;> by_cases hy : y = k <;>
      norm_num [A, B, hx, hy, Ne.symm, eq_comm]

private theorem tail_unit_mem_span {m : ℕ} {j k : Fin m} (hjk : j ≠ k) (a : ℝ) :
    unit (some j) (some k) ∈ complexSpan a := by
  have hmem : (∑ z : Fin 4, phase z • averageOuter a (.inr (⟨(j,k), hjk⟩, z))) ∈
      complexSpan a :=
    Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (average_mem_span a _)
  rw [pair_weighted hjk] at hmem
  exact (Submodule.smul_mem_iff _ (show (48/25 : ℂ) ≠ 0 by norm_num)).mp hmem


private theorem mem_complexSpan {m : ℕ} {a : ℝ} (ha : a ≠ 0) (X : FrameMatrix m)
    (hX : (witness a * X).trace = 0) : X ∈ complexSpan a := by
  let shiftingUnit (j k : Fin m) : FrameMatrix m :=
    unit (some j) (some k) +
      if j = k then (a : ℂ)^2 • unit none none else 0
  let B : FrameMatrix m := ∑ j : Fin m, ∑ k : Fin m, X (.some j) (.some k) • shiftingUnit j k
  let C : FrameMatrix m := ∑ j : Fin m,
    (X none (.some j) • unit none (.some j) + X (.some j) none • unit (.some j) none)
  have hB : B ∈ complexSpan a := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    by_cases h : j = k
    · subst k
      simpa [shiftingUnit, ← average_single] using average_mem_span a (.inl j)
    · simpa [shiftingUnit, h] using tail_unit_mem_span h a
  have hC : C ∈ complexSpan a := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (cross_unit_mem_span ha j)
    · exact Submodule.smul_mem _ _
        (by simpa only [adjoint_unit] using span_adjoint a (cross_unit_mem_span ha j))
  have h00 : X none none = (a : ℂ)^2 * ∑ j : Fin m, X (.some j) (.some j) := by
    simp only [witness, Matrix.trace, Fintype.sum_option, Matrix.diag_apply, diagonal_mul,
      neg_one_mul, ← Finset.mul_sum] at hX
    linear_combination -hX
  have hEq : B + C = X := by
    ext i l
    simp only [B, C, shiftingUnit, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    cases i <;> cases l
    · simp only [unit, Matrix.single_apply, Option.some_ne_none, false_and, ite_false, and_self,
        add_zero, zero_add, mul_zero, h00]
      have hinner (j k : Fin m) :
          (if j = k then (a : ℂ)^2 • Matrix.single none none 1 else
              (0 : FrameMatrix m)) none none =
            if j = k then (a : ℂ)^2 else 0 := by
        by_cases h : j = k <;> simp [h]
      simp_rw [hinner, mul_ite, mul_zero]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_mul, true_and,
        ite_false, Finset.sum_const_zero, add_zero]
      ring
    · rename_i l
      have hinner (j k : Fin m) :
          (if j = k then (a : ℂ)^2 • unit (m := m) none none else 0) none (some l) = 0 := by
        by_cases h : j = k <;> simp [h, unit]
      simp_rw [hinner]
      simp [unit, Matrix.single_apply, mul_ite]
    · rename_i i
      have hinner (j k : Fin m) :
          (if j = k then (a : ℂ)^2 • unit (m := m) none none else 0) (some i) none = 0 := by
        by_cases h : j = k <;> simp [h, unit]
      simp_rw [hinner]
      simp [unit, Matrix.single_apply, mul_ite]
    · rename_i i l
      have hinner (j k : Fin m) :
          (if j = k then (a : ℂ)^2 • unit (m := m) none none else 0) (some i) (some l) = 0 := by
        by_cases h : j = k <;> simp [h, unit]
      simp_rw [hinner]
      simp [unit, Matrix.single_apply, mul_ite, ite_and]
  rw [← hEq]
  exact Submodule.add_mem _ hB hC

theorem exists_real_coefficients {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : a ≠ 0)
    (X : FrameMatrix m) (hHerm : X.IsHermitian) (hTrace : (witness a * X).trace = 0) :
    ∃ c : Label m → ℝ, (∑ p, c p • effect a (some p)) = X := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_complexSpan ha X hTrace)
  have hStar := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_sum, hHerm.eq] at hStar
  simp_rw [Matrix.conjTranspose_smul, fun p : Label m =>
    (outer_posSemidef (vector a p)).isHermitian.eq] at hStar
  have hRe (z : ℂ) : (z.re : ℂ) = (1/2 : ℂ) * (z + star z) := by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  refine ⟨fun p => (c p).re / weight m, ?_⟩
  calc
    (∑ p : Label m, ((c p).re / weight m) • effect a (some p)) =
        ∑ p : Label m, (c p).re • outer (vector a p) := by
      apply Finset.sum_congr rfl
      intro p _
      change ((c p).re / weight m) • (weight m • outer (vector a p)) = _
      rw [smul_smul, div_mul_cancel₀ _ (weight_pos hm).ne']
    _ = (1/2 : ℂ) • ((∑ p : Label m, c p • outer (vector a p)) +
        (∑ p : Label m, star (c p) • outer (vector a p))) := by
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [← add_smul, smul_smul, ← hRe]
      rfl
    _ = X := by
      rw [hc, hStar, ← two_smul ℂ X, smul_smul]
      norm_num


private noncomputable def rawVector {m : ℕ} (a : ℝ) : Option (Label m) → Coordinate m → ℂ
  | none => center
  | some p => vector a p

private theorem raw_outer_eq_smul {m : ℕ} {a : ℝ} (ha : a ≠ 0)
    (i j : Option (Label m)) (r : ℂ)
    (h : outer (rawVector a i) = r • outer (rawVector a j)) : i = j := by
  have ha' := Complex.ofReal_ne_zero.mpr ha
  cases i <;> cases j
  · rfl
  · rename_i p
    exfalso
    obtain ⟨x, hx⟩ := vector_tail_nonzero a p
    have hr : r ≠ 0 := by
      intro hz
      have hh := congrFun (congrFun h none) none
      simp [hz, rawVector, center, outer, vecMulVec_apply] at hh
    have hh := congrFun (congrFun h (some x)) none
    have hzero : 0 = r * (vector a p (some x) * (a : ℂ)) := by
      simpa only [rawVector, outer, vecMulVec_apply, Pi.star_apply, vector, center,
        Matrix.smul_apply, smul_eq_mul, zero_mul, show star (a : ℂ) = a by simp] using hh
    exact (mul_ne_zero hr (mul_ne_zero hx ha')) hzero.symm
  · rename_i p
    exfalso
    obtain ⟨x, hx⟩ := vector_tail_nonzero a p
    have hh := congrFun (congrFun h (some x)) none
    have hzero : vector a p (some x) * (a : ℂ) = 0 := by
      simpa only [rawVector, outer, vecMulVec_apply, Pi.star_apply, vector, center,
        Matrix.smul_apply, smul_eq_mul, zero_mul, mul_zero, show star (a : ℂ) = a by simp] using hh
    exact (mul_ne_zero hx ha') hzero
  · rename_i p q
    exact congrArg some (outer_eq_smul_iff ha p q r h)

private theorem vector_dot {m : ℕ} (a : ℝ) (p : Label m) :
    star (vector a p) ⬝ᵥ vector a p = (a : ℂ)^2 + 1 := by
  simp only [dotProduct, Fintype.sum_option, Pi.star_apply, vector,
    show star (a : ℂ) = a by simp, ← pow_two]
  have h (x : Fin m) :
      star (phase p.2 * tail p.1 x) * (phase p.2 * tail p.1 x) =
      star (tail p.1 x) * tail p.1 x := by
    calc
      _ = (star (tail p.1 x) * tail p.1 x) * (star (phase p.2) * phase p.2) := by
        rw [star_mul]
        ring
      _ = _ := by rw [phase_norm, mul_one]
  simp_rw [h]
  rw [tail_norm]

private theorem outer_scaled {m : ℕ} (r : ℝ) (v : Coordinate m → ℂ) :
    outer ((r : ℂ) • v) = r^2 • outer v := by
  ext x y
  simp only [outer, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow, star_mul,
    show star (r : ℂ) = r by simp]
  ring

theorem exists_unit_frame {m : ℕ} {a : ℝ} (ha : a ≠ 0) :
    ∃ (v : Option (Label m) → Coordinate m → ℂ) (k : Option (Label m) → ℝ),
      k none = centerWeight m a ∧
      (∀ i, star (v i) ⬝ᵥ v i = 1) ∧
      (∀ i j, i ≠ j → ∀ r s : ℝ, 0 < r → 0 < s →
        r • vecMulVec (v i) (star (v i)) ≠ s • vecMulVec (v j) (star (v j))) ∧
      (∀ i, effect a i = k i • vecMulVec (v i) (star (v i))) ∧
      (∀ i, (-witness a * vecMulVec (v i) (star (v i))).trace =
        if i = none then 1 else 0) := by
  let d : ℝ := Real.sqrt (1+a^2)
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd₂ : d^2 = 1+a^2 := Real.sq_sqrt (by positivity)
  let f : Option (Label m) → ℝ := fun i => if i = none then 1 else d⁻¹
  let v (i : Option (Label m)) : Coordinate m → ℂ := (f i : ℂ) • rawVector a i
  let k (i : Option (Label m)) : ℝ := if i = none then centerWeight m a else d^2 * weight m
  have hf (i : Option (Label m)) : 0 < f i := by
    cases i <;> simp [f, hd]
  have houter (i : Option (Label m)) : outer (v i) = (f i)^2 • outer (rawVector a i) :=
    outer_scaled _ _
  refine ⟨v, k, by simp [k], ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | none => simp [v, f, rawVector, center, dotProduct, Fintype.sum_option]
    | some p =>
        simp only [v, f, Option.some_ne_none, ite_false, rawVector, Complex.ofReal_inv,
          star_smul, smul_dotProduct, dotProduct_smul, vector_dot,
          show star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ by simp, smul_eq_mul]
        have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
        have hdc : (d : ℂ)^2 = 1 + (a : ℂ)^2 := by exact_mod_cast hd₂
        rw [add_comm ((a : ℂ)^2), ← hdc]
        field_simp
  · intro i j hij r s hr hs h
    change r • outer (v i) = s • outer (v j) at h
    rw [houter, houter, smul_smul, smul_smul] at h
    have hrf : r*(f i)^2 ≠ 0 := (mul_pos hr (sq_pos_of_pos (hf i))).ne'
    have hh := congrArg (fun X : FrameMatrix m => (r*(f i)^2)⁻¹ • X) h
    simp only [smul_smul, inv_mul_cancel₀ hrf, one_smul] at hh
    exact hij (raw_outer_eq_smul ha i j _ hh)
  · intro i
    change effect a i = k i • outer (v i)
    rw [houter, smul_smul]
    cases i with
    | none => simp [effect, f, k, rawVector, weightedOuter]
    | some p =>
        have hmul : (d^2 * weight m) * (d⁻¹)^2 = weight m := by
          field_simp
        simp only [f, k, rawVector, effect, Option.some_ne_none, ite_false, weightedOuter, hmul]
  · intro i
    change (-witness a * outer (v i)).trace = _
    rw [houter, Matrix.mul_smul, Matrix.neg_mul, Matrix.trace_smul, Matrix.trace_neg]
    cases i with
    | none => simp [f, rawVector, trace_witness_center]
    | some p => simp [rawVector, trace_witness_outer]

theorem exists_all_real_coefficients {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : a ≠ 0)
    (hweight : centerWeight m a ≠ 0)
    (X : FrameMatrix m) (hHerm : X.IsHermitian) :
    ∃ c : Option (Label m) → ℝ, (∑ i, c i • effect a i) = X := by
  let z := (witness a * X).trace
  have hstar : star z = z := by
    rw [show z = (witness a * X).trace by rfl, ← Matrix.trace_conjTranspose,
      Matrix.conjTranspose_mul, hHerm.eq, (witness_isHermitian a).eq, Matrix.trace_mul_comm]
  have hz : (z.re : ℂ) = z := by
    have hzi := congrArg Complex.im hstar
    apply Complex.ext
    · simp
    · simp at hzi ⊢
      linarith
  let r : ℝ := -z.re / centerWeight m a
  let Y := X - r • effect a (none : Option (Label m))
  have hY : Y.IsHermitian := by
    apply hHerm.sub
    change (r • (centerWeight m a • outer (center (m := m)))).IsHermitian
    rw [smul_smul]
    exact (outer_posSemidef (center (m := m))).isHermitian.smul
      (show star (r * centerWeight m a : ℝ) = r * centerWeight m a by simp)
  have htr : (witness a * Y).trace = 0 := by
    dsimp only [Y]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      trace_witness_effect]
    simp only [ite_true, Complex.real_smul]
    change z - (r : ℂ) * -(centerWeight m a : ℂ) = 0
    rw [← hz]
    norm_cast
    change z.re - (-z.re / centerWeight m a) * -centerWeight m a = 0
    field_simp
    ring
  obtain ⟨c, hc⟩ := exists_real_coefficients hm ha Y hY htr
  let v : Option (Label m) → ℝ := fun i => i.elim r c
  refine ⟨v, ?_⟩
  rw [Fintype.sum_option]
  change r • effect a none + (∑ p : Label m, c p • effect a (some p)) = X
  rw [hc]
  exact add_sub_cancel _ _

end ExplicitFrame

end Incompressible
