import OMAStatements.S_arxiv_2007_15160_c2
import Mathlib

namespace SloshProof
open MeasureTheory Filter Set intervalIntegral

lemma int_arctan (c : ℝ) (hc : 0 < c) :
    ∫ t in (0 : ℝ)..1, Real.arctan (Real.sqrt (1 - t ^ 2) * c) =
      Real.pi / 2 * ((Real.sqrt (1 + c ^ 2) - 1) / c) := by
  set k := Real.sqrt (1 + c ^ 2) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (by positivity)
  have hk2 : k ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t * Real.arctan (Real.sqrt (1 - t ^ 2) * c)
      - Real.arcsin t / c + k / c * Real.arctan (t / (Real.sqrt (1 - t ^ 2) * k)))
      (Real.arctan (Real.sqrt (1 - x ^ 2) * c)) x := by
    intro x hx
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    set s := Real.sqrt (1 - x ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h1
    have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1.le
    have ds : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-x / s) x := by
      have := ((hasDerivAt_pow 2 x).const_sub 1).sqrt h1.ne'
      convert this using 1
      rw [← hs]; field_simp; push_cast; ring
    have d1 := (hasDerivAt_id x).mul ((ds.mul_const c).arctan)
    have d2 := (Real.hasDerivAt_arcsin (x := x) (by linarith [hx.1]) (by linarith [hx.2])).div_const c
    have d3 := (((hasDerivAt_id x).div (ds.mul_const k) (by simp only [← hs]; positivity)).arctan).const_mul (k / c)
    have := (d1.sub d2).add d3
    refine this.congr_deriv ?_
    simp only [id, Pi.div_apply, ← hs]
    have e1 : (1 : ℝ) + (s * c) ^ 2 ≠ 0 := by positivity
    have e2 : (1 : ℝ) + (x / (s * k)) ^ 2 = (1 + (s * c) ^ 2) / (s * k) ^ 2 := by
      field_simp
      nlinarith [hk2, hs2]
    rw [e2]
    have hx2 : x ^ 2 = 1 - s ^ 2 := by linarith
    field_simp
    ring_nf
    have hk4 : k ^ 4 = (1 + c ^ 2) ^ 2 := by rw [← hk2]; ring
    simp only [hk4, hk2, hx2]
    ring
  have hci : IntervalIntegrable (fun t : ℝ => Real.arctan (Real.sqrt (1 - t ^ 2) * c)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h0 : Tendsto (fun t : ℝ => t * Real.arctan (Real.sqrt (1 - t ^ 2) * c)
      - Real.arcsin t / c + k / c * Real.arctan (t / (Real.sqrt (1 - t ^ 2) * k))) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ => t * Real.arctan (Real.sqrt (1 - t ^ 2) * c)
      - Real.arcsin t / c + k / c * Real.arctan (t / (Real.sqrt (1 - t ^ 2) * k))) 0 := by
      have : Real.sqrt (1 - (0 : ℝ) ^ 2) * k ≠ 0 := by simp [hk0.ne']
      fun_prop (disch := assumption)
    have := hcont.tendsto
    simp at this
    simpa using this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℝ => t * Real.arctan (Real.sqrt (1 - t ^ 2) * c)
      - Real.arcsin t / c + k / c * Real.arctan (t / (Real.sqrt (1 - t ^ 2) * k))) (nhdsWithin 1 (Iio 1))
      (nhds (0 - (Real.pi / 2) / c + k / c * (Real.pi / 2))) := by
    refine Tendsto.add (Tendsto.sub ?_ ?_) (Tendsto.const_mul _ ?_)
    · have : Continuous (fun t : ℝ => t * Real.arctan (Real.sqrt (1 - t ^ 2) * c)) := by fun_prop
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    · have : Continuous (fun t : ℝ => Real.arcsin t / c) := by fun_prop
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    · refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
      refine Tendsto.pos_mul_atTop (C := 1) one_pos (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2) * k) := by fun_prop
        have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
        simpa using this
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
        have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact mul_pos (Real.sqrt_pos.2 this) hk0
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto one_pos hd hci h0 h1]
  field_simp
  ring

lemma int_term (x : ℝ) (h0 : 0 < x) (h1 : x < Real.pi / 2) :
    ∫ t in (0 : ℝ)..1, Real.arctan (Real.sqrt (1 - t ^ 2) * Real.sin (2 * x) / (1 - Real.cos (2 * x))) =
      Real.pi / 2 * Real.tan (Real.pi / 4 - x / 2) := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq x
  have e : ∀ t : ℝ, Real.sqrt (1 - t ^ 2) * Real.sin (2 * x) / (1 - Real.cos (2 * x)) =
      Real.sqrt (1 - t ^ 2) * (Real.cos x / Real.sin x) := by
    intro t
    have : 1 - Real.cos (2 * x) = 2 * Real.sin x ^ 2 := by rw [Real.cos_two_mul]; linarith
    rw [this, Real.sin_two_mul]; field_simp
  simp_rw [e]
  rw [int_arctan _ (by positivity)]
  congr 1
  have e2 : Real.sqrt (1 + (Real.cos x / Real.sin x) ^ 2) = 1 / Real.sin x := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; linarith
  rw [e2]
  set y := Real.pi / 4 - x / 2 with hy
  have hx : x = Real.pi / 2 - 2 * y := by rw [hy]; ring
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsx : Real.sin x = 1 - 2 * Real.sin y ^ 2 := by
    rw [hx, Real.sin_pi_div_two_sub, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq y]
  have hcx : Real.cos x = 2 * Real.sin y * Real.cos y := by
    rw [hx, Real.cos_pi_div_two_sub, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  have : (1 / Real.sin x - 1) / (Real.cos x / Real.sin x) = (1 - Real.sin x) / Real.cos x := by field_simp
  rw [this, div_eq_div_iff hc.ne' hcy.ne', hcx, hsx]; ring

open OMA.S_arxiv_2007_15160_c2

lemma theta_cont (q : ℕ) : Continuous (theta q) := by
  unfold theta; fun_prop

lemma int_theta (q : ℕ) (hq : 1 ≤ q) :
    ∫ t in (0 : ℝ)..1, theta q t =
      -(Real.pi / 2 * ∑ k ∈ Finset.Ico 1 q, Real.tan (k * Real.pi / (4 * q))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold theta
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum]
  swap
  · intro j _; exact Continuous.intervalIntegrable (by fun_prop) _ _
  congr 1
  have hr := Finset.sum_Ico_reflect (fun j : ℕ => ∫ t in (0 : ℝ)..1, Real.arctan
    (Real.sqrt (1 - t ^ 2) * Real.sin (j * Real.pi / q) / (1 - Real.cos (j * Real.pi / q)))) 1 (Nat.le_succ q)
  have : Finset.Ico (q + 1 - q) (q + 1 - 1) = Finset.Ico 1 q := by congr 1; omega
  rw [this] at hr
  rw [Finset.mul_sum, ← hr]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hj
  have hc : ((q - j : ℕ) : ℝ) = q - j := Nat.cast_sub h2.le
  have hj0 : (0 : ℝ) < j := by exact_mod_cast h1
  have hjq : (j : ℝ) < q := by exact_mod_cast h2
  have := int_term ((q - j : ℕ) * Real.pi / (2 * q)) (by rw [hc]; have := sub_pos.2 hjq; positivity)
    (by rw [hc, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos])
  have e1 : 2 * (((q - j : ℕ) : ℝ) * Real.pi / (2 * q)) = ((q - j : ℕ) : ℝ) * Real.pi / q := by field_simp
  rw [e1] at this
  rw [this, hc]
  congr 2
  field_simp; ring

lemma coeff (L M : ℝ) (q r : ℕ) (hq : 1 ≤ q) (hr : 1 ≤ r) (σ : ℝ) :
    edgeTerm M q r σ + surfaceTerm L M q r σ = L * M / (4 * Real.pi) * σ ^ 2 +
          (L + M * (corner q + corner r - 1)) / (2 * Real.pi) * σ := by
  have hpi := Real.pi_pos
  unfold edgeTerm surfaceTerm corner
  rw [intervalIntegral.integral_add ((theta_cont q).intervalIntegrable _ _)
    ((theta_cont r).intervalIntegrable _ _), int_theta q hq, int_theta r hr]
  have e : ∀ n : ℕ, ∑ m ∈ Finset.range (n / 2), M * σ / (Real.pi * Real.sin ((2 * m + 1) * (Real.pi / (2 * n))))
      = M * σ / Real.pi * ∑ m ∈ Finset.range (n / 2), 1 / Real.sin ((2 * m + 1) * (Real.pi / (2 * n))) := by
    intro n; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [div_mul_div_comm, mul_one]
  rw [e q, e r]
  have par : ((q * r % 2 : ℕ) : ℝ) + (if q % 2 = r % 2 then (0 : ℝ) else 1 / 2) =
      (((q % 2 : ℕ) : ℝ) + ((r % 2 : ℕ) : ℝ)) / 2 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;>
      simp [Nat.mul_mod, h, h']
  have par' : ((q * r % 2 : ℕ) : ℝ) = (((q % 2 : ℕ) : ℝ) + ((r % 2 : ℕ) : ℝ)) / 2 -
    (if q % 2 = r % 2 then (0 : ℝ) else 1 / 2) := by linarith
  rw [par']
  generalize (if q % 2 = r % 2 then (0 : ℝ) else 1 / 2) = κ
  field_simp
  ring

lemma tan_pi_8 : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have a : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have b : Real.sin (Real.pi / 4) = 2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [Real.cos_pi_div_four] at a
  rw [Real.sin_pi_div_four] at b
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne']
  have : 2 * Real.cos (Real.pi / 8) * (Real.sin (Real.pi / 8) -
    (Real.sqrt 2 - 1) * Real.cos (Real.pi / 8)) = 0 := by nlinarith
  have := (mul_eq_zero.1 this).resolve_left (by positivity)
  linarith

end SloshProof

open OMA.S_arxiv_2007_15160_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L M q r _ _ hq hr _
    unfold Conjecture19
    simp_rw [SloshProof.coeff L M q r hq hr]
  · simp [corner]
  · have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have e1 : Real.pi / (2 * 2) = Real.pi / 4 := by ring
    have e2 : Real.pi / (4 * 2) = Real.pi / 8 := by ring
    have : Real.sqrt 2 ≠ 0 := by positivity
    simp [corner, e1, e2, SloshProof.tan_pi_8]
    field_simp
    nlinarith
