import OMAStatements.S_mo_368364_c2
import Mathlib

namespace Y3_368364
open InnerProductSpace Laplacian Gradient OMA.S_mo_368364_c2

lemma gen (n : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ < 1) :
      (1 - ‖x‖ ^ 2) * (Δ f) x - c * inner ℝ x (∇ f x) =
        (1 - ‖x‖ ^ 2) * ((Δ f) x +
          inner ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) => c / 2 * Real.log (1 - ‖y‖ ^ 2)) x) (∇ f x)) := by
  have hp : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1).log hp.ne').const_mul (c / 2)
  rw [inner_gradient_left, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

noncomputable def w (n : ℕ) (c s : ℝ) : ℝ := s ^ (1 - (n : ℝ)) * (1 - s ^ 2) ^ (-c / 2)

lemma base_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]

lemma w_pos (n : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < w n c s :=
  mul_pos (Real.rpow_pos_of_pos hs.1 _) (Real.rpow_pos_of_pos (base_pos hs) _)

lemma w_deriv (n : ℕ) (c : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (w n c) (w n c s * ((1 - n) / s + c * s / (1 - s ^ 2))) s := by
  have hb := base_pos hs
  have h0 := hs.1
  have h1 : HasDerivAt (fun s : ℝ => s ^ (1 - (n : ℝ))) _ s := (hasDerivAt_id s).rpow_const (Or.inl h0.ne')
  have h2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ (-c / 2)) _ s :=
    ((hasDerivAt_pow 2 s).const_sub 1).rpow_const (Or.inl hb.ne')
  refine (h1.mul h2).congr_deriv ?_
  simp only [id]
  rw [Real.rpow_sub_one h0.ne', Real.rpow_sub_one hb.ne']
  unfold w
  push_cast
  field_simp

lemma w_cont (n : ℕ) (c : ℝ) : ContinuousOn (w n c) (Set.Ioo 0 1) := fun _ hs =>
  (w_deriv n c hs).continuousAt.continuousWithinAt

lemma s_deriv (n : ℕ) (c : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt (scale n c) (w n c r) r := by
  have hsub : Set.uIcc (1 / 2) r ⊆ Set.Ioo (0 : ℝ) 1 :=
    (Set.ordConnected_Ioo).uIcc_subset (by norm_num) hr
  exact intervalIntegral.integral_hasDerivAt_right ((w_cont n c).mono hsub).intervalIntegrable
    ((w_cont n c).stronglyMeasurableAtFilter isOpen_Ioo r hr) (w_deriv n c hr).continuousAt

lemma half_sub {r : ℝ} (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩

lemma s_half (n : ℕ) (c : ℝ) : scale n c (1 / 2) = 0 := by simp [scale]

lemma s_mono (n : ℕ) (c : ℝ) : StrictMonoOn (scale n c) (Set.Ioo (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun r hr =>
    (s_deriv n c (half_sub ⟨hr.1.le, hr.2⟩)).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ioo] at hr
  rw [(s_deriv n c (half_sub ⟨hr.1.le, hr.2⟩)).deriv]
  exact w_pos n c (half_sub ⟨hr.1.le, hr.2⟩)

lemma ode (n : ℕ) (c : ℝ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - r ^ 2) * (deriv (deriv (scale n c)) r + ((n : ℝ) - 1) / r * deriv (scale n c) r)
        - c * r * deriv (scale n c) r = 0 := by
  have he : deriv (scale n c) =ᶠ[nhds r] w n c := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using (s_deriv n c ht).deriv
  rw [he.deriv_eq, (w_deriv n c hr).deriv, (s_deriv n c hr).deriv]
  have := base_pos hr
  have := hr.1
  field_simp
  ring

/-- comparison of two functions on `[1/2, 1)` by their derivatives -/
lemma compare {G H g h : ℝ → ℝ} (hG : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt G (g s) s)
    (hH : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt H (h s) s) (hgh : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, g s ≤ h s)
    {r : ℝ} (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) : G r - G (1 / 2) ≤ H r - H (1 / 2) := by
  have hm : MonotoneOn (fun s => H s - G s) (Set.Ico (1 / 2) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun s hs => ((hH s hs).sub (hG s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hH s (interior_subset hs)).sub (hG s (interior_subset hs))).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    have hs' := interior_subset hs
    have e := ((hH s hs').sub (hG s hs')).deriv
    have e' : deriv (fun s => H s - G s) s = h s - g s := e
    rw [e']; linarith [hgh s hs']
  have := hm (show (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 by norm_num) hr hr.1
  simp only at this
  linarith

lemma bdd (n : ℕ) (c : ℝ) (hn : 1 ≤ n) (hc : 0 ≤ c) (h2 : c < 2) : BddAbove (scale n c '' Set.Ioo (1 / 2) 1) := by
  set K : ℝ := (1 / 2 : ℝ) ^ (1 - (n : ℝ)) with hK
  have hKp : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < 1 - c / 2 := by linarith
  have hG : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt (fun s : ℝ => -(K / (1 - c / 2)) * (1 - s) ^ (1 - c / 2))
      (K * (1 - s) ^ (-c / 2)) s := by
    intro s hs
    have hp : 0 < 1 - s := by linarith [hs.2]
    have := (((hasDerivAt_id s).const_sub 1).rpow_const (p := 1 - c / 2) (Or.inl hp.ne')).const_mul (-(K / (1 - c / 2)))
    refine this.congr_deriv ?_
    simp only [id]
    rw [show 1 - c / 2 - 1 = -c / 2 by ring]
    have ha' := ha.ne'
    generalize 1 - c / 2 = a at *
    field_simp
  refine ⟨K / (1 - c / 2) * (1 - 1 / 2) ^ (1 - c / 2), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have := compare (fun s hs => s_deriv n c (half_sub hs)) hG (fun s hs => ?_) ⟨hr.1.le, hr.2⟩
  · rw [s_half] at this
    have h3 : 0 ≤ K / (1 - c / 2) * (1 - r) ^ (1 - c / 2) :=
      mul_nonneg (div_nonneg hKp.le ha.le) (Real.rpow_nonneg (by linarith [hr.2]) _)
    linarith
  · have hs' := half_sub hs
    have hp : 0 < 1 - s := by linarith [hs.2]
    refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num) hs.1 (by linarith)) ?_
      (Real.rpow_nonneg (base_pos hs').le _) hKp.le
    exact Real.rpow_le_rpow_of_nonpos hp (by nlinarith [hs'.1, hs'.2]) (by linarith)

lemma unbdd (n : ℕ) (c : ℝ) (hn : 1 ≤ n) (h2 : 2 ≤ c) : ¬ BddAbove (scale n c '' Set.Ioo (1 / 2) 1) := by
  rintro ⟨M, hM⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hG : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, HasDerivAt (fun s : ℝ => -(1 / 2) * Real.log (1 - s)) (1 / (2 * (1 - s))) s := by
    intro s hs
    have hp : 0 < 1 - s := by linarith [hs.2]
    have := (((hasDerivAt_id s).const_sub 1).log hp.ne').const_mul (-(1 / 2 : ℝ))
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  set t := 2 * |M| + 2 with ht
  have hab := abs_nonneg M
  have hMa := le_abs_self M
  have he : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have he0 := Real.exp_pos (-t)
  have hr : 1 - Real.exp (-t) / 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have := compare hG (fun s hs => s_deriv n c (half_sub hs)) (fun s hs => ?_) ⟨hr.1.le, hr.2⟩
  · have hle := hM ⟨_, hr, rfl⟩
    rw [s_half] at this
    have e1 : 1 - (1 - Real.exp (-t) / 2) = Real.exp (-t) * (1 / 2) := by ring
    rw [e1, Real.log_mul he0.ne' (by norm_num), Real.log_exp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
    linarith
  · have hs' := half_sub hs
    have hb := base_pos hs'
    have hp : 0 < 1 - s := by linarith [hs.2]
    have a1 : 1 ≤ s ^ (1 - (n : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs'.1 hs'.2.le (by linarith)
    have a2 : (1 - s ^ 2)⁻¹ ≤ (1 - s ^ 2) ^ (-c / 2) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hb (by nlinarith [hs'.1]) (by linarith)
    have a3 : 1 / (2 * (1 - s)) ≤ (1 - s ^ 2)⁻¹ := by
      rw [← one_div]; exact one_div_le_one_div_of_le hb (by nlinarith [hs'.1, hs'.2])
    have a4 : 0 ≤ (1 - s ^ 2) ^ (-c / 2) := Real.rpow_nonneg hb.le _
    unfold w
    nlinarith

end Y3_368364

theorem OMA.solution : type_of% @OMA.S_mo_368364_c2.main :=
  ⟨Y3_368364.gen, fun n c => ⟨Y3_368364.s_mono n c, Y3_368364.ode n c⟩,
   fun n c hn hc => ⟨fun h => lt_of_not_ge fun h2 => Y3_368364.unbdd n c hn h2 h, Y3_368364.bdd n c hn hc⟩⟩
