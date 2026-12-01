import OMAStatements.S_mo_108895
import Mathlib

namespace OMA.S_mo_108895

private lemma hasSum_poissonPMF (lam : ℝ) : HasSum (poissonPMF lam) 1 := by
  have h1 : HasSum (fun k : ℕ => lam ^ k / (k.factorial : ℝ)) (Real.exp lam) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam)
  have h2 := h1.mul_left (Real.exp (-lam))
  have he : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [he] at h2
  refine h2.congr_fun fun k => ?_
  unfold poissonPMF
  ring

private noncomputable def counterNu : ℕ → ℝ :=
  fun k => if k = 0 then (1 / 8 : ℝ) else if k = 8 then (7 / 8 : ℝ) else 0

private lemma counterNu_isDist : IsDistWithMoments counterNu 7 := by
  have hsupp : ∀ (f : ℕ → ℝ), (∀ k ∉ ({0, 8} : Finset ℕ), f k = 0) →
      Summable f ∧ ∑' k : ℕ, f k = f 0 + f 8 := by
    intro f hf
    refine ⟨summable_of_ne_finset_zero (s := ({0, 8} : Finset ℕ)) (fun k hk => hf k hk), ?_⟩
    rw [tsum_eq_sum (s := ({0, 8} : Finset ℕ)) (fun k hk => hf k hk)]
    rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 8)]
  have h0 : ∀ k, 0 ≤ counterNu k := by
    intro k; unfold counterNu; split_ifs <;> norm_num
  have h1 := hsupp counterNu (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [counterNu, hk.1, hk.2])
  have h2 := hsupp (fun k => (k : ℝ) * counterNu k) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [counterNu, hk.1, hk.2])
  have h3 := hsupp (fun k => ((k : ℝ) - 7) ^ 2 * counterNu k) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [counterNu, hk.1, hk.2])
  refine ⟨h0, ?_, h2.1, ?_, h3.1, ?_⟩
  · rw [h1.2]; simp [counterNu]; norm_num
  · rw [h2.2]; simp [counterNu]; norm_num
  · rw [h3.2]; simp [counterNu]; norm_num

private theorem p_disproof :
    ¬ (∀ lam : ℝ, 0 < lam → ∀ ν : ℕ → ℝ, IsDistWithMoments ν lam →
      tvDist (poissonPMF 1) (poissonPMF lam) ≤ tvDist (poissonPMF 1) ν) := by
  intro H
  have hineq := H 7 (by norm_num) counterNu counterNu_isDist
  have hμ := hasSum_poissonPMF 1
  have hρ := hasSum_poissonPMF 7
  have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hm1 : (100 / 272 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ (by norm_num) he_pos]
    linarith
  have hm1_lt : Real.exp (-1) < (100 / 271 : ℝ) := by
    rw [Real.exp_neg, ← one_div, div_lt_div_iff₀ he_pos (by norm_num)]
    linarith
  have hupper : tvDist (poissonPMF 1) counterNu < (7 / 8 : ℝ) := by
    unfold tvDist
    let d : ℕ → ℝ := fun k => |poissonPMF 1 k - counterNu k| - poissonPMF 1 k
    have hd_zero : ∀ k ∉ ({0, 8} : Finset ℕ), d k = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hν0 : counterNu k = 0 := by simp [counterNu, hk.1, hk.2]
      have hμ0 : 0 ≤ poissonPMF 1 k := by unfold poissonPMF; positivity
      simp [d, hν0, abs_of_nonneg hμ0]
    have hd_sum : Summable d := summable_of_ne_finset_zero (s := ({0, 8} : Finset ℕ)) hd_zero
    have hsplit : (fun k => |poissonPMF 1 k - counterNu k|) = fun k => poissonPMF 1 k + d k := by
      ext k; simp [d]
    rw [hsplit, hμ.summable.tsum_add hd_sum, hμ.tsum_eq]
    rw [tsum_eq_sum (s := ({0, 8} : Finset ℕ)) hd_zero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 8)]
    have hμ0 : poissonPMF 1 0 = Real.exp (-1) := by simp [poissonPMF]
    have hμ8 : poissonPMF 1 8 = Real.exp (-1) / (40320 : ℝ) := by
      unfold poissonPMF; norm_num [Nat.factorial]
    have hd0 : d 0 = - (1 / 8 : ℝ) := by
      simp only [d, counterNu, ↓reduceIte, hμ0]
      rw [abs_of_nonneg (by linarith)]
      ring
    have hd8 : d 8 = (7 / 8 : ℝ) - 2 * poissonPMF 1 8 := by
      simp only [d, counterNu, show (8 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hle : poissonPMF 1 8 ≤ (7 / 8 : ℝ) := by rw [hμ8]; linarith
      rw [abs_of_nonpos (by linarith)]
      ring
    have hμ8_pos : 0 < poissonPMF 1 8 := by rw [hμ8]; positivity
    rw [hd0, hd8]
    linarith
  have hlower : (7 / 8 : ℝ) < tvDist (poissonPMF 1) (poissonPMF 7) := by
    unfold tvDist
    have hsub_sum : Summable (fun k => poissonPMF 1 k - poissonPMF 7 k) :=
      hμ.summable.sub hρ.summable
    have habs_sum : Summable (fun k => |poissonPMF 1 k - poissonPMF 7 k|) := by
      refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) (hμ.summable.add hρ.summable)
      have h1 : 0 ≤ poissonPMF 1 k := by unfold poissonPMF; positivity
      have h2 : 0 ≤ poissonPMF 7 k := by unfold poissonPMF; positivity
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
    have htot_sum : Summable (fun k => |poissonPMF 1 k - poissonPMF 7 k| + (poissonPMF 1 k - poissonPMF 7 k)) :=
      habs_sum.add hsub_sum
    have hge : ∑ k ∈ Finset.range 4, (|poissonPMF 1 k - poissonPMF 7 k| + (poissonPMF 1 k - poissonPMF 7 k)) ≤
        ∑' k : ℕ, (|poissonPMF 1 k - poissonPMF 7 k| + (poissonPMF 1 k - poissonPMF 7 k)) := by
      refine htot_sum.sum_le_tsum (Finset.range 4) fun k _ => ?_
      linarith [neg_abs_le (poissonPMF 1 k - poissonPMF 7 k)]
    have htsum_eq : ∑' k : ℕ, (|poissonPMF 1 k - poissonPMF 7 k| + (poissonPMF 1 k - poissonPMF 7 k)) =
        ∑' k : ℕ, |poissonPMF 1 k - poissonPMF 7 k| := by
      rw [habs_sum.tsum_add hsub_sum, hμ.summable.tsum_sub hρ.summable, hμ.tsum_eq, hρ.tsum_eq]
      ring
    have hfin : 2 * ∑ k ∈ Finset.range 4, (poissonPMF 1 k - poissonPMF 7 k) ≤
        ∑ k ∈ Finset.range 4, (|poissonPMF 1 k - poissonPMF 7 k| + (poissonPMF 1 k - poissonPMF 7 k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      linarith [le_abs_self (poissonPMF 1 k - poissonPMF 7 k)]
    have hcomp : ∑ k ∈ Finset.range 4, (poissonPMF 1 k - poissonPMF 7 k) =
        (8 / 3 : ℝ) * Real.exp (-1) - (269 / 3 : ℝ) * Real.exp (-7) := by
      simp [Finset.sum_range_succ, poissonPMF, Nat.factorial]
      ring
    have hm7 : Real.exp (-7) < (1 / 1000 : ℝ) := by
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hpow : (1000 : ℝ) < (Real.exp 1) ^ 7 := by
        have h1 : (271 / 100 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        linarith [show (1000 : ℝ) < (271 / 100 : ℝ) ^ 7 by norm_num]
      rw [Real.exp_neg, h7, ← one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  linarith

end OMA.S_mo_108895

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_108895.main) := OMA.S_mo_108895.p_disproof
