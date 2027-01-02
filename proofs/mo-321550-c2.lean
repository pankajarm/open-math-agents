import OMAStatements.S_mo_321550_c2
import Mathlib

/-!
(1) `z e^{-z} = ∑_{n ≥ 1} (-1)^{n-1} zⁿ/(n-1)!` and `x e^{-2x}` is integrable on `(0, ∞)`.
(2) If `c` and `c + d` were both good, so would be the polynomial `p(x) = ∑ dₙ xⁿ`; but `|p(x)| ≥ |d_m| x^m / 2` for large
`x`, where `m` is the largest index with `d_m ≠ 0`, so `|p(x)|²/x ≥ const/x` there, which is not integrable.
-/

namespace RayProof

open MeasureTheory Set OMA.S_mo_321550_c2

noncomputable def ex (n : ℕ) : ℂ := if n = 0 then 0 else (-1) ^ (n - 1) / ((n - 1).factorial : ℂ)

lemma ex_hasSum (z : ℂ) : HasSum (fun n => ex n * z ^ n) (z * Complex.exp (-z)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (-z)).mul_left z
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 : HasSum (fun n => ex (n + 1) * z ^ (n + 1)) (z * Complex.exp (-z)) := by
    refine (HasSum.congr_fun h ?_ : _)
    intro n
    simp only [ex, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    rw [neg_pow, pow_succ]
    ring
  rw [← hasSum_nat_add_iff' 1]
  have e0 : ∑ i ∈ Finset.range 1, ex i * z ^ i = 0 := by simp [ex]
  rw [e0, sub_zero]
  exact h2

lemma part1 : ∃ c : ℕ → ℂ, Good c ∧ c 0 = 0 ∧ ∀ z, series c z = z * Complex.exp (-z) := by
  have hs : ∀ z, series ex z = z * Complex.exp (-z) := fun z => (ex_hasSum z).tsum_eq
  refine ⟨ex, ⟨fun z => (ex_hasSum z).summable, ?_⟩, by simp [ex], hs⟩
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := 2) (by norm_num) one_pos two_pos
  refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx : 0 < x := hx
  simp only [Real.rpow_one]
  rw [hs, norm_mul, Complex.norm_real, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
  rw [mul_pow, ← Real.exp_nat_mul]
  field_simp
  ring_nf

lemma poly_lower (d : ℕ →₀ ℂ) (hd : d ≠ 0) : ∃ R a : ℝ, 1 ≤ R ∧ 0 < a ∧ ∀ x : ℝ, R ≤ x →
    a * x⁻¹ ≤ ‖∑ n ∈ d.support, d n * (x : ℂ) ^ n‖ ^ 2 / x := by
  have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  set m := d.support.max' hne
  have hm : m ∈ d.support := d.support.max'_mem hne
  have hdm : 0 < ‖d m‖ := norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hm)
  set B := ∑ n ∈ d.support.erase m, ‖d n‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨max 1 (2 * B / ‖d m‖), ‖d m‖ ^ 2 / 4, le_max_left _ _, by positivity, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hxB : 2 * B / ‖d m‖ ≤ x := le_trans (le_max_right _ _) hx
  have hxB' : 2 * B ≤ x * ‖d m‖ := by rwa [div_le_iff₀ hdm] at hxB
  rw [← Finset.add_sum_erase _ _ hm]
  have hlow : ∑ n ∈ d.support.erase m, ‖d n * (x : ℂ) ^ n‖ * x ≤ B * x ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnm : n < m := lt_of_le_of_ne (d.support.le_max' n (Finset.mem_of_mem_erase hn))
      (Finset.ne_of_mem_erase hn)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hnm) (norm_nonneg _)
  have htri : ‖d m * (x : ℂ) ^ m‖ - ‖∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n‖ ≤
      ‖d m * (x : ℂ) ^ m + ∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n‖ := by
    have := norm_sub_norm_le (d m * (x : ℂ) ^ m) (-(∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n))
    rwa [norm_neg, sub_neg_eq_add] at this
  have hsum : ‖∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n‖ * x ≤ B * x ^ m := by
    refine le_trans ?_ hlow
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) hx0.le
  have hmx : ‖d m * (x : ℂ) ^ m‖ = ‖d m‖ * x ^ m := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  set P := ‖d m * (x : ℂ) ^ m + ∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n‖
  set Q := ‖∑ n ∈ d.support.erase m, d n * (x : ℂ) ^ n‖
  have hxm : 1 ≤ x ^ m := one_le_pow₀ hx1
  have hQ : Q ≤ ‖d m‖ * x ^ m / 2 := by
    rw [le_div_iff₀ two_pos]
    have : Q * x * 2 ≤ ‖d m‖ * x ^ m * x := by nlinarith [pow_pos hx0 m]
    nlinarith
  have hP : ‖d m‖ * x ^ m / 2 ≤ P := by rw [hmx] at htri; linarith
  have hP2 : (‖d m‖ / 2) ^ 2 ≤ P ^ 2 := by
    have h1 : ‖d m‖ / 2 ≤ ‖d m‖ * x ^ m / 2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) (h1.trans hP) 2
  rw [div_eq_mul_inv (P ^ 2)]
  have : ‖d m‖ ^ 2 / 4 = (‖d m‖ / 2) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hP2 (inv_nonneg.mpr hx0.le)

lemma part2 (c : ℕ → ℂ) (hc : Good c) (d : ℕ →₀ ℂ) (hd : d ≠ 0) : ¬ Good (c + ⇑d) := by
  intro hcd
  set p : ℝ → ℂ := fun x => ∑ n ∈ d.support, d n * (x : ℂ) ^ n
  have hp : ∀ x : ℝ, p x = series (c + ⇑d) x - series c x := by
    intro x
    have hsd : Summable fun n => d n * (x : ℂ) ^ n :=
      summable_of_ne_finset_zero (s := d.support) (fun n hn => by
        rw [Finsupp.notMem_support_iff.mp hn, zero_mul])
    have e : series (c + ⇑d) x = series c x + ∑' n, d n * (x : ℂ) ^ n := by
      simp only [series, Pi.add_apply, add_mul]
      exact (hc.1 x).tsum_add hsd
    rw [e, add_sub_cancel_left, tsum_eq_sum (s := d.support) (fun n hn => by
      rw [Finsupp.notMem_support_iff.mp hn, zero_mul])]
  have hpc : Continuous p := by
    refine continuous_finsetSum _ fun n _ => continuous_const.mul ((Complex.continuous_ofReal).pow n)
  have hint : IntegrableOn (fun x : ℝ => ‖p x‖ ^ 2 / x) (Ioi 0) := by
    have hsum := (hc.2.add hcd.2).const_mul 2
    refine hsum.mono' ?_ ?_
    · exact (((hpc.norm.pow 2).measurable.div measurable_id).aestronglyMeasurable).restrict
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx : 0 < x := hx
      rw [hp x, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h := norm_sub_le (series (c + ⇑d) x) (series c x)
      have h2 : ‖series (c + ⇑d) ↑x - series c ↑x‖ ^ 2 ≤
          2 * (‖series c ↑x‖ ^ 2 + ‖series (c + ⇑d) ↑x‖ ^ 2) := by
        nlinarith [norm_nonneg (series (c + ⇑d) ↑x - series c ↑x), norm_nonneg (series c ↑x),
          norm_nonneg (series (c + ⇑d) ↑x), sq_nonneg (‖series c ↑x‖ - ‖series (c + ⇑d) ↑x‖)]
      simp only [Pi.add_apply]
      rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hx]
      linarith
  obtain ⟨R, a, hR, ha, hlow⟩ := poly_lower d hd
  have hint' : IntegrableOn (fun x : ℝ => ‖p x‖ ^ 2 / x) (Ioi R) :=
    hint.mono_set (Ioi_subset_Ioi (by linarith))
  have hinv : IntegrableOn (fun x : ℝ => a * x⁻¹) (Ioi R) := by
    refine hint'.mono' ?_ ?_
    · exact (measurable_inv.const_mul a).aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
      have hx : R < x := hx
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hlow x hx.le
  have := hinv.const_mul a⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at this
  exact not_integrableOn_Ioi_inv this

end RayProof

theorem OMA.solution : type_of% @OMA.S_mo_321550_c2.main :=
  ⟨RayProof.part1, RayProof.part2⟩
