import OMAStatements.S_mo_478132
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_478132.main := by
  have hI1 : ∀ d : ℕ, (Fintype.card (Nat.Partition d) : ℝ) ≤ 2 ^ d := by
    intro d
    have h1 : Fintype.card (Nat.Partition d) ≤ Fintype.card (Composition d) :=
      Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    rw [composition_card] at h1
    have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le d 1)
    exact_mod_cast h1.trans h2
  have hI2 : ∀ d : ℕ, 1 ≤ d → 2 ^ d * d ≤ (3 * d) ^ (3 * d ^ 3 + 3 * d ^ 2) := by
    intro d hd
    calc 2 ^ d * d ≤ (3 * d) ^ d * (3 * d) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) d) (by omega)
      _ = (3 * d) ^ (d + 1) := (pow_succ _ _).symm
      _ ≤ (3 * d) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.one_le_pow 2 d hd])
  have hI4 : ∀ d : ℕ, 1 ≤ d → Real.exp (4 * d) * d ≤ (3 * (d:ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) := by
    intro d hd
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d:ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d:ℝ)]
    have h2 : Real.exp (4 * d) * d ≤ Real.exp (4 * d) * Real.exp d :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have h3 : Real.exp (4 * d) * Real.exp d = Real.exp 1 ^ (5 * d) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; push_cast; ring_nf
    have h4 : Real.exp 1 ^ (5 * d) ≤ (3:ℝ) ^ (5 * d) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
    have h5 : (3:ℝ) ^ (5 * d) ≤ (3 * (d:ℝ)) ^ (5 * d) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h6 : (3 * (d:ℝ)) ^ (5 * d) ≤ (3 * (d:ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.one_le_pow 2 d hd])
    linarith [h2, h3, h4, h5, h6]
  constructor
  · apply squeeze_zero' (Eventually.of_forall fun d => by positivity) _
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hD : (0:ℝ) < (3 * (d:ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) := by positivity
    rw [div_le_div_iff₀ hD hd', one_mul]
    have := hI2 d hd
    have h3 : ((2 ^ d * d : ℕ) : ℝ) ≤ (((3 * d) ^ (3 * d ^ 3 + 3 * d ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h3
    nlinarith [hI1 d]
  · have hnn : ∀ d : ℕ, 0 ≤ ((1 / (4 * (d : ℝ) * Real.sqrt 3)) *
          Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)) := by
      intro d
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp
      · have : (0:ℝ) < d := by exact_mod_cast h
        positivity
    apply squeeze_zero' (Eventually.of_forall hnn) _ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hD : (0:ℝ) < (3 * (d:ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) := by positivity
    have hsq : Real.sqrt (2 * (d:ℝ) / 3) ≤ d :=
      Real.sqrt_le_iff.mpr ⟨hd'.le, by nlinarith⟩
    have hexp : Real.exp (Real.pi * Real.sqrt (2 * (d:ℝ) / 3)) ≤ Real.exp (4 * d) :=
      Real.exp_le_exp.mpr (mul_le_mul Real.pi_le_four hsq (Real.sqrt_nonneg _) (by norm_num))
    have hA0 : 0 ≤ 1 / (4 * (d:ℝ) * Real.sqrt 3) := by positivity
    have hA1 : 1 / (4 * (d:ℝ) * Real.sqrt 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1:ℝ) ≤ Real.sqrt 3 := by
        rw [show (1:ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith
    have hnum : 1 / (4 * (d:ℝ) * Real.sqrt 3) *
        Real.exp (Real.pi * Real.sqrt (2 * (d:ℝ) / 3)) ≤ Real.exp (4 * d) := by
      calc 1 / (4 * (d:ℝ) * Real.sqrt 3) * Real.exp (Real.pi * Real.sqrt (2 * (d:ℝ) / 3))
          ≤ 1 * Real.exp (4 * d) := mul_le_mul hA1 hexp (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (4 * d) := one_mul _
    rw [div_le_div_iff₀ hD hd', one_mul]
    nlinarith [hI4 d hd]
