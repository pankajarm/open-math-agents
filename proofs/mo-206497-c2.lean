import OMAStatements.S_mo_206497_c2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_206497_c2 Filter Topology

private lemma modal (ω a τ t : ℝ) (hω : 0 < ω) (ht : t ≠ τ) :
    HasDerivAt (q ω a τ) (v ω a τ t) t ∧
    HasDerivAt (v ω a τ) ((if t < τ then a else 0) - ω^2 * q ω a τ t) t := by
  have hd : HasDerivAt (fun s : ℝ => max (s-τ) 0) (if t < τ then 0 else 1) t := by
    rcases lt_or_gt_of_ne ht with h|h
    · rw [if_pos h]
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with s hs
      exact max_eq_right (sub_nonpos.mpr hs.le)
    · rw [if_neg h.not_gt]
      apply ((hasDerivAt_id' t).sub_const τ).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with s hs
      exact max_eq_left (sub_nonneg.mpr hs.le)
  have hp := (hasDerivAt_id' t).const_mul ω
  have hq := hd.const_mul ω
  constructor
  · convert! ((hq.cos.sub hp.cos).const_mul (a / ω^2)) using 1
    unfold v
    by_cases h : t < τ
    · rw [if_pos h, max_eq_right (sub_nonpos.mpr h.le)]
      simp only [mul_zero, Real.sin_zero]
      field_simp
      <;> ring
    · rw [if_neg h]
      field_simp
      <;> ring
  · convert! ((hp.sin.sub hq.sin).const_mul (a / ω)) using 1
    unfold q
    by_cases h : t < τ
    · rw [if_pos h, if_pos h, max_eq_right (sub_nonpos.mpr h.le)]
      simp only [mul_zero, Real.cos_zero]
      field_simp
      <;> ring
    · rw [if_neg h, if_neg h]
      field_simp
      <;> ring

private lemma energyBound (P x y τ t : ℝ) (i : Mode) :
    energy P x y τ i t ≤ 8 * P^2 *
      (1 / ((i.1 : ℝ) + 1)^2 * (1 / ((i.2 : ℝ) + 1)^2)) := by
  let ω := freq i
  let a := load P x y i
  have hw : 0 < ω := by unfold ω freq; positivity
  have htrig (f : ℝ → ℝ) (h : ∀ t, |f t| ≤ 1) (r s : ℝ) : (f r - f s)^2 ≤ 4 := by
    obtain ⟨ha, hb⟩ := abs_le.mp (h r)
    obtain ⟨hc, hd⟩ := abs_le.mp (h s)
    nlinarith [mul_nonneg (show 0 ≤ 2 - (f r - f s) by linarith)
      (show 0 ≤ 2 + (f r - f s) by linarith)]
  have ha : a^2 ≤ P^2 := by
    have hm (z r : ℝ) : |z * Real.sin r| ≤ |z| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    apply sq_le_sq.mpr
    unfold a load
    exact (hm _ _).trans (hm _ _)
  have hw' : ((i.1 : ℝ) + 1)^2 * ((i.2 : ℝ) + 1)^2 ≤ ω^2 := by
    unfold ω freq
    nlinarith [sq_nonneg (((i.1 : ℝ) + 1)^2), sq_nonneg (((i.2 : ℝ) + 1)^2),
      mul_nonneg (sq_nonneg ((i.1 : ℝ) + 1)) (sq_nonneg ((i.2 : ℝ) + 1))]
  let c := Real.cos (ω * max (t-τ) 0) - Real.cos (ω*t)
  let s := Real.sin (ω*t) - Real.sin (ω * max (t-τ) 0)
  calc
    _ = (c^2 + s^2) * a^2 / ω^2 := by
      change (ω * (a / ω^2 * c))^2 + (a / ω * s)^2 = _
      field_simp
      <;> ring
    _ ≤ 8 * P^2 / (((i.1 : ℝ) + 1)^2 * ((i.2 : ℝ) + 1)^2) := by
      apply div_le_div₀ (by positivity) _ (by positivity) hw'
      apply mul_le_mul _ ha (sq_nonneg _) (by norm_num)
      exact (add_le_add (htrig Real.cos Real.abs_cos_le_one _ _)
        (htrig Real.sin Real.abs_sin_le_one _ _)).trans (by norm_num)
    _ = _ := by rw [div_eq_mul_inv, mul_inv, one_div, one_div]

theorem OMA.solution : type_of% @OMA.S_mo_206497_c2.main := by
  intro P x y τ hτ
  have hf : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
  have hb := (hf.mul_of_nonneg hf (by intro n; dsimp; positivity)
    (by intro n; dsimp; positivity)).mul_left (8 * P^2)
  have hnn (i : Mode) (t : ℝ) : 0 ≤ energy P x y τ i t := by
    unfold energy
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, fun t => Summable.of_nonneg_of_le (fun i => hnn i t)
    (fun i => energyBound P x y τ t i) hb, ?_⟩
  · intro i
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, fun t ht => modal _ _ _ t (by unfold freq; positivity) ht⟩
    · simp [q, hτ.le]
    · simp [v, hτ.le]
    · unfold q; fun_prop
    · unfold v; fun_prop
  · refine continuous_tsum (f := energy P x y τ) ?_ hb ?_
    · intro i; unfold energy q v; fun_prop
    · intro i t
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn i t)]
      exact energyBound P x y τ t i
