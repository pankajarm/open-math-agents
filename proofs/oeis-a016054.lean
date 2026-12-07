import OMAStatements.S_oeis_a016054
import Mathlib

namespace OMA.W274

theorem pv4_sub (v : ℕ) (hv : v ∈ OMA.S_oeis_a016054.primeValues 4) : v = 5 := by
  obtain ⟨hvp, p, hp, -, hrep⟩ := hv
  unfold OMA.S_oeis_a016054.repunit at hrep
  have h3 : (3 : ℤ) ∣ (4 : ℤ) ^ p - 1 := by
    have := sub_dvd_pow_sub_pow (4 : ℤ) 1 p
    simpa using this
  obtain ⟨w, hw⟩ := h3
  have hw' : (4 : ℤ) ^ p - 1 = 3 * w := hw
  rw [show (4 : ℤ) - 1 = 3 by norm_num, hw', Int.mul_ediv_cancel_left _ (by norm_num)] at hrep
  -- 3 v = 4^p - 1
  have key : (3 : ℤ) * v = ((2 : ℤ) ^ p - 1) * ((2 : ℤ) ^ p + 1) := by
    rw [hrep, ← hw']
    have : (4 : ℤ) ^ p = ((2 : ℤ) ^ p) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; ring
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have : (3 : ℤ) * v = 15 := by rw [key]; norm_num
    omega
  · exfalso
    have hp3 : 3 ≤ p := by
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    have ht : (8 : ℤ) ≤ 2 ^ p := by
      calc (8 : ℤ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp3
    set t : ℤ := 2 ^ p with htdef
    have hpz : Prime (v : ℤ) := Nat.prime_iff_prime_int.mp hvp
    have hdvd : (v : ℤ) ∣ (t - 1) * (t + 1) := ⟨3, by rw [← key]; ring⟩
    have hv2 : (2 : ℤ) ≤ v := by exact_mod_cast hvp.two_le
    rcases hpz.dvd_or_dvd hdvd with h | h
    · have hle := Int.le_of_dvd (by linarith) h
      nlinarith
    · have hle := Int.le_of_dvd (by linarith) h
      nlinarith

theorem count_le (x : ℝ) : OMA.S_oeis_a016054.primeCount 4 x ≤ 1 := by
  unfold OMA.S_oeis_a016054.primeCount
  have hsub : OMA.S_oeis_a016054.primeValues 4 ∩ {v : ℕ | (v : ℝ) ≤ x} ⊆ {5} := by
    intro v hv
    exact pv4_sub v hv.1
  calc _ ≤ ({5} : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.finite_singleton 5)
    _ = 1 := Set.ncard_singleton 5

theorem five_mem : (OMA.S_oeis_a016054.primeValues 4).Nonempty := by
  refine ⟨5, by norm_num, 2, Nat.prime_two, Or.inl (by norm_num), ?_⟩
  unfold OMA.S_oeis_a016054.repunit
  norm_num

end OMA.W274

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) := by
  intro h
  have H := h 4 (by decide) OMA.W274.five_mem
  have hb : ((4 : ℤ).natAbs : ℝ) = 4 := by norm_num
  simp only [hb] at H
  have hg : Tendsto (fun x : ℝ => Real.logb 4 (Real.logb 4 x)) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp (Real.tendsto_logb_atTop (by norm_num))
  have hinv : Tendsto (fun x : ℝ => (Real.logb 4 (Real.logb 4 x))⁻¹) atTop (𝓝 0) :=
    hg.inv_tendsto_atTop
  have H0 : Tendsto (fun x : ℝ => (OMA.S_oeis_a016054.primeCount 4 x : ℝ) /
      Real.logb 4 (Real.logb 4 x)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    · filter_upwards [hg.eventually_gt_atTop 0] with x hx
      positivity
    · filter_upwards [hg.eventually_gt_atTop 0] with x hx
      rw [div_eq_mul_inv]
      have : (OMA.S_oeis_a016054.primeCount 4 x : ℝ) ≤ 1 := by
        exact_mod_cast OMA.W274.count_le x
      have hi : 0 < (Real.logb 4 (Real.logb 4 x))⁻¹ := inv_pos.mpr hx
      nlinarith
  have := tendsto_nhds_unique H H0
  exact (Real.exp_pos _).ne' this
