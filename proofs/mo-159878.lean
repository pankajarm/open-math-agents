import OMAStatements.S_mo_159878
import Mathlib
-- Credit: @pankajarm

noncomputable def x197w4E (t y : ℝ) : ℝ := Real.exp (-y ^ 2 / (4 * t) - Real.log t / 2)

theorem x197w4_hd {f g : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hfg : ∀ y, g y = f y)
    (hab : a = b) : HasDerivAt g b x := by
  rw [← hab]; exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)

noncomputable def x197w4U (t y : ℝ) : ℝ := x197w4E t y + |y| + |y - Real.pi|

theorem x197w4_dt (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => x197w4E s x) (x197w4E t x * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -x ^ 2 / (4 * s)) (x ^ 2 / (4 * t ^ 2)) t := by
    have := ((hasDerivAt_id t).const_mul 4).inv (by simp; exact ht.ne')
    have := this.const_mul (-x ^ 2)
    refine x197w4_hd this (fun s => ?_) ?_
    · simp only [Pi.inv_apply, id]; ring
    · simp only [id]; field_simp
  have h2 : HasDerivAt (fun s : ℝ => Real.log s / 2) (t⁻¹ / 2) t :=
    (Real.hasDerivAt_log ht.ne').div_const 2
  have := (h1.sub h2).exp
  refine x197w4_hd this (fun s => ?_) ?_
  · simp only [x197w4E, Pi.sub_apply]
  · simp only [x197w4E, Pi.sub_apply]; ring

theorem x197w4_dx (t x : ℝ) (_ht : 0 < t) :
    HasDerivAt (fun y => x197w4E t y) (x197w4E t x * (-x / (2 * t))) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (4 * t) - Real.log t / 2) (-(2 * x) / (4 * t)) x := by
    have := ((hasDerivAt_pow 2 x).neg.div_const (4 * t)).sub_const (Real.log t / 2)
    refine x197w4_hd this (fun y => ?_) ?_
    · simp only [Pi.neg_apply]
    · simp only [Nat.cast_ofNat]; ring
  refine x197w4_hd h1.exp (fun y => ?_) ?_
  · rfl
  · unfold x197w4E; ring

theorem x197w4_dxx (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (fun r => x197w4E t r * (-r / (2 * t)))
      (x197w4E t x * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) x := by
  have := (x197w4_dx t x ht).mul ((hasDerivAt_id x).neg.div_const (2 * t))
  refine x197w4_hd this (fun r => ?_) ?_
  · simp only [Pi.mul_apply, Pi.neg_apply, id]
  · simp only [Pi.neg_apply, id]; field_simp; ring

theorem x197w4_ev (t x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (fun y => x197w4U t y) =ᶠ[nhds x] (fun y => x197w4E t y + Real.pi) := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp only [x197w4U]
  rw [abs_of_pos hy.1, abs_of_neg (by linarith [hy.2])]
  ring

theorem x197w4_dU (t x : ℝ) (ht : 0 < t) (hx : x ∈ Set.Ioo (0 : ℝ) Real.pi) :
    deriv (fun y => x197w4U t y) x = x197w4E t x * (-x / (2 * t)) := by
  rw [(x197w4_ev t x hx).deriv_eq]
  exact ((x197w4_dx t x ht).add_const _).deriv

theorem x197w4_Ediff (t y : ℝ) : DifferentiableAt ℝ (fun y => x197w4E t y) y := by
  unfold x197w4E; fun_prop

theorem x197w4_nd0 (t : ℝ) : ¬ DifferentiableAt ℝ (fun y => x197w4U t y) 0 := by
  intro h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => |y - Real.pi|) 0 :=
    (differentiableAt_abs (by simp [Real.pi_ne_zero])).comp 0 ((differentiableAt_id).sub_const _)
  have h3 := (h.sub (x197w4_Ediff t 0)).sub h2
  have e : (fun y : ℝ => |y|) =
      ((fun y => x197w4U t y) - fun y => x197w4E t y) - fun y => |y - Real.pi| := by
    funext y; simp only [x197w4U, Pi.sub_apply]; ring
  rw [← e] at h3
  exact not_differentiableAt_abs_zero h3

theorem x197w4_ndpi (t : ℝ) : ¬ DifferentiableAt ℝ (fun y => x197w4U t y) Real.pi := by
  intro h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => |y|) Real.pi :=
    differentiableAt_abs Real.pi_ne_zero
  have hg : DifferentiableAt ℝ
      (((fun y => x197w4U t y) - fun y => x197w4E t y) - fun y => |y|)
      ((fun y : ℝ => y + Real.pi) 0) := by
    simpa using (h.sub (x197w4_Ediff t Real.pi)).sub h2
  have h3 := hg.comp 0 ((differentiableAt_id).add_const Real.pi)
  have e : (fun y : ℝ => |y|) =
      (((fun y => x197w4U t y) - fun y => x197w4E t y) - fun y => |y|) ∘
        (fun y : ℝ => id y + Real.pi) := by
    funext y; simp only [x197w4U, Pi.sub_apply, Function.comp, id]; ring_nf
  rw [← e] at h3
  exact not_differentiableAt_abs_zero h3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159878.main) := by
  intro H
  obtain ⟨M, hM⟩ := H 1 one_pos x197w4U ⟨1 + Real.pi + Real.pi, fun x hx => by
      have h0 : x197w4E 0 x = 1 := by simp [x197w4E]
      simp only [x197w4U, h0]
      rw [abs_of_nonpos (a := x - Real.pi) (by linarith [hx.2]), abs_of_nonneg hx.1]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, Real.pi_pos]⟩
    (fun t ht x hx => by
      have hd1 : deriv (fun s => x197w4U s x) t =
          x197w4E t x * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
        have e : (fun s => x197w4U s x) = fun s => x197w4E s x + (|x| + |x - Real.pi|) := by
          funext s; simp only [x197w4U]; ring
        rw [e]
        exact ((x197w4_dt t x ht.1).add_const (|x| + |x - Real.pi|)).deriv
      have hd2 : deriv (fun r => deriv (fun y => x197w4U t y) r) x =
          x197w4E t x * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
        have hev : (fun r => deriv (fun y => x197w4U t y) r) =ᶠ[nhds x]
            (fun r => x197w4E t r * (-r / (2 * t))) := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with r hr
          exact x197w4_dU t r ht.1 hr
        rw [hev.deriv_eq]
        exact (x197w4_dxx t x ht.1).deriv
      rw [hd1, hd2]; ring)
    (fun t _ => ⟨deriv_zero_of_not_differentiableAt (x197w4_nd0 t),
      deriv_zero_of_not_differentiableAt (x197w4_ndpi t)⟩)
  -- choose a small time
  set t : ℝ := min (1 / 2) (1 / (8 * (|M| + 1))) with htdef
  have hM1 : 0 < |M| + 1 := by positivity
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ 1 / (8 * (|M| + 1)) := min_le_right _ _
  have hpi : t < Real.pi := by linarith [Real.pi_gt_three]
  have hb := hM t ⟨ht0, by linarith⟩ t ⟨ht0, hpi⟩
  have hd1 : deriv (fun s => x197w4U s t) t =
      x197w4E t t * (t ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
    have e : (fun s => x197w4U s t) = fun s => x197w4E s t + (|t| + |t - Real.pi|) := by
      funext s; simp only [x197w4U]; ring
    rw [e]
    exact ((x197w4_dt t t ht0).add_const (|t| + |t - Real.pi|)).deriv
  rw [hd1] at hb
  have hE : 3 / 4 ≤ x197w4E t t := by
    have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le (by linarith)
    have h1 := Real.add_one_le_exp (-t ^ 2 / (4 * t) - Real.log t / 2)
    have h2 : -t ^ 2 / (4 * t) = -t / 4 := by field_simp
    unfold x197w4E; rw [h2] at h1 ⊢; nlinarith
  have hq : t ^ 2 / (4 * t ^ 2) - 1 / (2 * t) = 1 / 4 - 1 / (2 * t) := by
    field_simp
  rw [hq] at hb
  have hinv : 8 * (|M| + 1) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]; rw [le_div_iff₀ (by positivity)] at ht2; linarith
  have hneg : 1 / 4 - 1 / (2 * t) ≤ -(1 / (4 * t)) := by
    have : 1 / (2 * t) = 2 * (1 / (4 * t)) := by field_simp; ring
    have h4 : 1 / 4 ≤ 1 / (4 * t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have h4t : 1 / (4 * t) = (1 / t) / 4 := by field_simp
  have hpos : 0 ≤ 1 / (4 * t) := by positivity
  have hval : x197w4E t t * (1 / 4 - 1 / (2 * t)) ≤ -(3 / 4) * (1 / (4 * t)) := by
    nlinarith
  have := neg_abs_le (x197w4E t t * (1 / 4 - 1 / (2 * t)))
  have hMa := le_abs_self M
  rw [h4t] at hval
  nlinarith
