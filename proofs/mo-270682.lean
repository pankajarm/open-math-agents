import OMAStatements.S_mo_270682
import Mathlib

-- Credit: @pankajarm

theorem OMA.helper270682 (K : Type*) [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (b : K) (hb : b ≠ 0) (hb1 : ‖b‖ < 1) : ¬ ∃ a : ℤ → K, Filter.Tendsto a Filter.cofinite (nhds 0) ∧
      ∀ n : ℕ, HasSum (fun i => a i * (OMA.S_mo_270682.coeffZ i n : K) * (b^2)^n) (b^n) := by
  rintro ⟨a, ha, hs⟩
  obtain ⟨M, hM⟩ := (ha.norm).bddAbove_range_of_cofinite
  have hM' : ∀ i, ‖a i‖ ≤ M := fun i => hM ⟨i, rfl⟩
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM' 0)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have key : ∀ n : ℕ, ‖b‖ ^ n ≤ M * ‖b‖ ^ (2 * n) := by
    intro n
    have h1 := (hs n).tsum_eq
    have h2 := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (f := fun i => a i * (OMA.S_mo_270682.coeffZ i n : K) * (b^2)^n)
      (C := M * ‖b‖ ^ (2 * n)) (by positivity) (by
        intro i
        rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
        have := IsUltrametricDist.norm_intCast_le_one K (OMA.S_mo_270682.coeffZ i n)
        have h3 : ‖a i‖ * ‖((OMA.S_mo_270682.coeffZ i n : ℤ) : K)‖ ≤ M :=
          le_trans (mul_le_of_le_one_right (norm_nonneg _) this) (hM' i)
        exact mul_le_mul_of_nonneg_right h3 (by positivity))
    rw [h1, norm_pow] at h2
    exact h2
  have ht : Filter.Tendsto (fun n : ℕ => M * ‖b‖ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hbpos.le hb1).const_mul M
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).exists
  have h := key n
  have hp : 0 < ‖b‖ ^ n := pow_pos hbpos n
  have : ‖b‖ ^ (2 * n) = ‖b‖ ^ n * ‖b‖ ^ n := by rw [two_mul, pow_add]
  rw [this] at h
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_270682.main :=
  fun K _ _ _ _ b hb hb1 => OMA.helper270682 K b hb hb1
