import OMAStatements.S_mo_290794_c2
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_290794_c2 PowerSeries Finset

private noncomputable def extractB (u : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => (u n - ∑ k ∈ range n, if _ : k < n then
      (if k+1 ∣ n+1 then (k+1 : ℕ) * extractB u (k+1) else 0) else 0) / (n+1 : ℕ)
termination_by m => m
decreasing_by omega

private lemma extractB_spec (u : ℕ → ℚ) : divisorSum (extractB u) = u := by
  funext n
  unfold divisorSum
  rw [sum_range_succ, if_pos (dvd_refl _)]
  have eq : extractB u (n+1) =
      (u n - ∑ k ∈ range n, if k+1 ∣ n+1 then (k+1 : ℕ) * extractB u (k+1) else 0) / (n+1 : ℕ) := by
    rw [extractB]
    congr 2
    apply sum_congr rfl
    intro k hk
    rw [dif_pos (mem_range.mp hk)]
  rw [eq, mul_div_cancel₀ _ (by positivity), add_sub_cancel]

private lemma sameB (b c : ℕ → ℚ) (h0 : b 0 = c 0)
    (h : divisorSum b = divisorSum c) : b = c := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ m =>
      have e := congrFun h m
      unfold divisorSum at e
      rw [sum_range_succ, sum_range_succ, if_pos (dvd_refl _), if_pos (dvd_refl _)] at e
      have hsum :
          (∑ k ∈ range m, if k+1 ∣ m+1 then (k+1 : ℕ) * b (k+1) else 0) =
          (∑ k ∈ range m, if k+1 ∣ m+1 then (k+1 : ℕ) * c (k+1) else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [ih _ (Nat.succ_lt_succ (mem_range.mp hk))]
      rw [hsum] at e
      exact mul_left_cancel₀ (by positivity : ((m+1 : ℕ) : ℚ) ≠ 0) (add_left_cancel e)

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_290794_c2.main := by
  intro F h0
  constructor
  · let H := derivative ℚ F * F⁻¹
    let b := extractB (fun n => coeff n H)
    have bh : PowerSeries.mk (divisorSum b) = H := by
      unfold b
      rw [extractB_spec]
      ext n
      rw [coeff_mk]
    have hp : constantCoeff F ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff, h0]
      exact one_ne_zero
    refine ⟨b, ⟨by unfold b; rw [extractB], ?_⟩, ?_⟩
    · rw [bh]
      unfold H
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ hp, mul_one]
    · rintro c ⟨hc, he⟩
      apply sameB c b (by rw [hc]; unfold b; rw [extractB])
      have e : PowerSeries.mk (divisorSum c) = PowerSeries.mk (divisorSum b) := by
        rw [bh]
        unfold H
        rw [he, mul_assoc, PowerSeries.mul_inv_cancel _ hp, mul_one]
      funext i
      simpa only [coeff_mk] using congrArg (coeff i) e
  · intro h1 h2 h3 h4 h5 h6 b hb
    have eq (n : ℕ) := congrArg (coeff n) hb.2
    have e0 := eq 0
    have e1 := eq 1
    have e2 := eq 2
    have e3 := eq 3
    have e4 := eq 4
    have e5 := eq 5
    norm_num [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coeff_mk, divisorSum, sum_range_succ, h0, h1, h2, h3, h4, h5, h6] at e0 e1 e2 e3 e4 e5
    have b1 : b 1 = 1 := by linarith
    have b2 : b 2 = 3 := by linarith
    have b3 : b 3 = 6 := by linarith
    have b6 : b 6 = 20 := by linarith
    exact ⟨b1, b2, b3, b6, by norm_num [b1, b2, b3, b6]⟩
