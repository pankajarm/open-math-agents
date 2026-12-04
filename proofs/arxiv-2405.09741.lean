import OMAStatements.S_arxiv_2405_09741
import Mathlib

namespace OMA.W250

open scoped ENNReal NNReal

theorem step_one (μ : PMF ℕ) : OMA.S_arxiv_2405_09741.binaryStep μ 1 =
    μ 0 * μ 2 + μ 1 * μ 1 + μ 2 * μ 0 := by
  unfold OMA.S_arxiv_2405_09741.binaryStep
  rw [PMF.bind_apply]
  have h : ∀ x, (μ.map fun y => x + y - 1) 1 = if x ≤ 2 then μ (2 - x) else 0 := by
    intro x
    rw [PMF.map_apply]
    split_ifs with hx
    · rw [tsum_eq_single (2 - x)]
      · rw [if_pos (by omega)]
      · intro y hy; rw [if_neg (by omega)]
    · rw [ENNReal.tsum_eq_zero.2]; intro y; rw [if_neg (by omega)]
  simp_rw [h]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
  · intro x hx; simp at hx; rw [if_neg (by omega), mul_zero]

theorem sum3 (μ : PMF ℕ) : (μ 0).toReal + (μ 1).toReal + (μ 2).toReal ≤ 1 := by
  have : μ 0 + μ 1 + μ 2 ≤ 1 := by
    have := ENNReal.sum_le_tsum (f := μ) (Finset.range 3)
    rw [PMF.tsum_coe] at this; simpa [Finset.sum_range_succ] using this
  have h2 := ENNReal.toReal_mono (by simp) this
  rw [ENNReal.toReal_add (by simp [PMF.apply_ne_top]) (PMF.apply_ne_top _ _),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h2
  simpa using h2

theorem rec_mass (μ : PMF ℕ) : OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep μ) 1 =
    OMA.S_arxiv_2405_09741.mass μ 1 ^ 2 +
      2 * OMA.S_arxiv_2405_09741.mass μ 0 * OMA.S_arxiv_2405_09741.mass μ 2 := by
  unfold OMA.S_arxiv_2405_09741.mass
  rw [step_one]
  simp only [ENNReal.toReal_add, ENNReal.toReal_mul, ne_eq, ENNReal.add_eq_top,
    ENNReal.mul_eq_top, PMF.apply_ne_top, not_false_eq_true, and_false, false_and, or_self]
  ring

theorem inv_ineq (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (h : a + b + m ≤ 1)
    (hb2 : b ≤ 1 / 2) : b ^ 2 + 2 * a * m ≤ 1 / 2 := by
  nlinarith [sq_nonneg (a - m), mul_nonneg ha hm]

theorem grow_ineq (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (h : a + b + m ≤ 1)
    (hb2 : 1 / 2 ≤ b) : 5 / 4 * (1 - b) ≤ 1 - (b ^ 2 + 2 * a * m) := by
  nlinarith [sq_nonneg (a - m), mul_nonneg ha hm]

end OMA.W250

namespace OMA.W250

open scoped ENNReal NNReal

theorem init_le (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (hc : 0 < OMA.S_arxiv_2405_09741.tailMass ν) :
    OMA.S_arxiv_2405_09741.tailMass ν ≤
      1 - OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.initial ν p hp) 1 := by
  have h1 : OMA.S_arxiv_2405_09741.initial ν p hp 1 ≤ ν 1 := by
    unfold OMA.S_arxiv_2405_09741.initial
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.ofFintype_apply, cond_true, cond_false, if_true]
    simp only [Bool.false_eq_true, if_false]
    rw [PMF.pure_apply_of_ne 0 1 one_ne_zero, mul_zero, add_zero]
    calc (p : ℝ≥0∞) * ν 1 ≤ 1 * ν 1 := by gcongr; exact_mod_cast hp
      _ = ν 1 := one_mul _
  have h2 : ν 1 + ν.toMeasure (Set.Ici 2) ≤ 1 := by
    rw [← PMF.toMeasure_apply_singleton ν 1 (MeasurableSet.singleton 1),
      ← MeasureTheory.measure_union _ measurableSet_Ici]
    · exact MeasureTheory.prob_le_one
    · rw [Set.disjoint_singleton_left]; simp
  have h3 := ENNReal.toReal_mono (by simp) h2
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (MeasureTheory.measure_ne_top _ _)] at h3
  have h4 := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h1
  unfold OMA.S_arxiv_2405_09741.tailMass OMA.S_arxiv_2405_09741.mass
  simp only [ENNReal.toReal_one] at h3
  linarith

end OMA.W250

open OMA.S_arxiv_2405_09741 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp _ hc n hn
  set c := tailMass ν with hcdef
  set B : ℕ → ℝ := fun k => mass (binaryStep^[k] (initial ν p hp)) 1 with hB
  have hstep : ∀ k, B (k + 1) = B k ^ 2 + 2 * mass (binaryStep^[k] (initial ν p hp)) 0 *
      mass (binaryStep^[k] (initial ν p hp)) 2 := by
    intro k
    simp only [hB, Function.iterate_succ_apply']
    exact OMA.W250.rec_mass _
  have hfacts : ∀ k, 0 ≤ mass (binaryStep^[k] (initial ν p hp)) 0 ∧ 0 ≤ B k ∧
      0 ≤ mass (binaryStep^[k] (initial ν p hp)) 2 ∧
      mass (binaryStep^[k] (initial ν p hp)) 0 + B k +
        mass (binaryStep^[k] (initial ν p hp)) 2 ≤ 1 := by
    intro k
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_⟩
    exact OMA.W250.sum3 _
  have hinv : ∀ k, B k ≤ 1 / 2 → B (k + 1) ≤ 1 / 2 := by
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := hfacts k
    rw [hstep]; exact OMA.W250.inv_ineq _ _ _ h0 h1 h2 h3 hk
  have hgrow : ∀ k, 1 / 2 ≤ B k → 5 / 4 * (1 - B k) ≤ 1 - B (k + 1) := by
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := hfacts k
    rw [hstep]; exact OMA.W250.grow_ineq _ _ _ h0 h1 h2 h3 hk
  have hinit : c ≤ 1 - B 0 := OMA.W250.init_le ν p hp hc
  have claim : ∀ k, (∃ j ≤ k, B j ≤ 1 / 2) ∨ (5 / 4 : ℝ) ^ k * c ≤ 1 - B k := by
    intro k
    induction k with
    | zero => right; simpa using hinit
    | succ k ih =>
      rcases ih with ⟨j, hj, hBj⟩ | ih
      · exact Or.inl ⟨j, by omega, hBj⟩
      · by_cases hk : B k ≤ 1 / 2
        · exact Or.inl ⟨k, by omega, hk⟩
        · right
          have := hgrow k (by linarith)
          rw [pow_succ]
          nlinarith
  have persist : ∀ j, B j ≤ 1 / 2 → ∀ m, j ≤ m → B m ≤ 1 / 2 := by
    intro j hj m hm
    induction m, hm using Nat.le_induction with
    | base => exact hj
    | succ m _ ih => exact hinv m ih
  set K := ⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1 with hKdef
  have hK : 1 < (5 / 4 : ℝ) ^ K * c := by
    have hlt : Real.logb (5 / 4) (1 / c) < (K : ℝ) := by
      rw [hKdef]; push_cast; exact Nat.lt_floor_add_one _
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 5 / 4) hlt
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at this
    have := mul_lt_mul_of_pos_right this hc
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  rcases claim K with ⟨j, hj, hBj⟩ | hc2
  · exact persist j hBj n (by omega)
  · have := (hfacts K).2.1
    linarith
