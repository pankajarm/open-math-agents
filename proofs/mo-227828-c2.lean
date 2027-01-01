import OMAStatements.S_mo_227828_c2
import Mathlib

namespace W227828

open MeasureTheory OMA.S_mo_227828_c2 Filter

lemma abs_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set ℝ) :
    |μ.real s - ν.real s| ≤ 1 := by
  have h1 : μ.real s ≤ 1 := measureReal_le_one
  have h2 : ν.real s ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ μ.real s := measureReal_nonneg
  have h4 : 0 ≤ ν.real s := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma kolm_le_tv (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kolm μ ν ≤ tv μ ν := by
  have hb : BddAbove (Set.range fun A : {s : Set ℝ // MeasurableSet s} =>
      |μ.real A.1 - ν.real A.1|) := ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_le_one μ ν _⟩
  unfold kolm tv
  refine ciSup_le fun t => ?_
  exact le_ciSup (f := fun A : {s : Set ℝ // MeasurableSet s} => |μ.real A.1 - ν.real A.1|) hb
    ⟨Set.Iic t, measurableSet_Iic⟩

lemma term (i : ℕ) (k : ℕ) : (((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ k = ((i : ℝ) + 1) ^ (-(k / 3 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

lemma S_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < S k n := by
  unfold S
  exact Finset.sum_pos (fun i _ => by positivity) ⟨0, by simp; omega⟩

lemma S4_ge (n : ℕ) (hn : 1 ≤ n) : 1 ≤ S 4 n := by
  unfold S
  have := Finset.single_le_sum (f := fun i : ℕ => (((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 4)
    (fun i _ => by positivity) (Finset.mem_range.2 (by omega : 0 < n))
  simpa using this

lemma S3_le (n : ℕ) : S 3 n ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : S 3 n = (harmonic n : ℝ) := by
    unfold S; rw [harmonic]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term]; norm_num; rw [Real.rpow_neg_one]
  rw [e]; exact h

lemma S2_ge (n : ℕ) : (n : ℝ) ^ (1 / 3 : ℝ) ≤ S 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [S]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i ∈ Finset.range n, (n : ℝ) ^ (-(2 / 3 : ℝ)) ≤
      (((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 2 := by
    intro i hi
    rw [term]
    have : (i : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.1 hi; exact_mod_cast this
    have e : (-(((2 : ℕ) : ℝ) / 3)) = -(2 / 3 : ℝ) := by norm_num
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
  have := Finset.card_nsmul_le_sum _ _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at this
  unfold S
  refine le_trans (le_of_eq ?_) this
  rw [show (n : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(2 / 3 : ℝ)) by
    rw [Real.rpow_one], ← Real.rpow_add hn']
  norm_num

lemma bound_tendsto :
    Tendsto (fun n : ℕ => (1 + Real.log n) / (n : ℝ) ^ (1 / 6 : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 6 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => x ^ (-(1 / 6 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h3 := (h2.add h1).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [Real.rpow_neg hn'.le, add_div, one_div]; norm_num

end W227828

open W227828 OMA.S_mo_227828_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_227828_c2.main := by
  refine ⟨fun μ ν _ _ => kolm_le_tv μ ν, ?_⟩
  refine squeeze_zero' ?_ ?_ bound_tendsto
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := S_pos 2 n hn; have := S_pos 3 n hn; have := S_pos 4 n hn
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 := S_pos 2 n hn
    have h3 := S_pos 3 n hn
    have h4 := S4_ge n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (S 3 n / S 2 n ^ (3 / 2 : ℝ)) / (Real.sqrt (S 4 n) / S 2 n) =
        S 3 n / (Real.sqrt (S 2 n) * Real.sqrt (S 4 n)) := by
      have : S 2 n ^ (3 / 2 : ℝ) = S 2 n * Real.sqrt (S 2 n) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' h2.le (by norm_num)]; norm_num
      rw [this]
      have : 0 < Real.sqrt (S 2 n) := Real.sqrt_pos.2 h2
      have : 0 < Real.sqrt (S 4 n) := Real.sqrt_pos.2 (by linarith)
      field_simp
    rw [e]
    have hs4 : 1 ≤ Real.sqrt (S 4 n) := by rw [Real.one_le_sqrt]; exact h4
    have hs2 : (n : ℝ) ^ (1 / 6 : ℝ) ≤ Real.sqrt (S 2 n) := by
      rw [Real.sqrt_eq_rpow]
      calc (n : ℝ) ^ (1 / 6 : ℝ) = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hn'.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (S2_ge n) (by norm_num)
    have hpos : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := by positivity
    calc S 3 n / (Real.sqrt (S 2 n) * Real.sqrt (S 4 n))
        ≤ S 3 n / ((n : ℝ) ^ (1 / 6 : ℝ) * 1) := by
          gcongr
      _ ≤ (1 + Real.log n) / (n : ℝ) ^ (1 / 6 : ℝ) := by
          rw [mul_one]; gcongr; exact S3_le n
