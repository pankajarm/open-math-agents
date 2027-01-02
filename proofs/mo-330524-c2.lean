import OMAStatements.S_mo_330524_c2
import Mathlib

namespace P3i
open OMA.S_mo_330524_c2

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ds {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun s => f (s, t)) (fderiv ℝ f (s, t) (1, 0)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (s, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact (hf (s, t)).hasFDerivAt.comp_hasDerivAt s h1

theorem dt {f : ℝ × ℝ → F} (hf : Differentiable ℝ f) (s t : ℝ) :
    HasDerivAt (fun t => f (s, t)) (fderiv ℝ f (s, t) (0, 1)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hf (s, t)).hasFDerivAt.comp_hasDerivAt t h1

theorem dint (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, f (s, t)) (∫ t in a..b, fderiv ℝ f (0, t) (1, 0)) 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact (Metric.closedBall (0 : ℝ) 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hcs : ∀ s, Continuous (fun t => f (s, t)) := fun s => hf.continuous.comp (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t => f (s, t)) (F' := fun s t => fderiv ℝ f (s, t) (1, 0)) (bound := fun _ => C)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall (fun s => (hcs s).aestronglyMeasurable)
  · exact (hcs 0).intervalIntegrable _ _
  · exact (hc.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun t ht s hs => hC (s, t) ⟨Metric.ball_subset_closedBall hs, ?_⟩)
    exact Set.uIoc_subset_uIcc ht
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ s _ => ds (hf.differentiable one_ne_zero) s t)

/-- first variation of the action -/
theorem var {n : ℕ} (H : ℝ × E n × E n → ℝ) (hH : ContDiff ℝ 1 H) (x y : ℝ × ℝ → E n)
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y) (a b : ℝ)
    (h : IsTrajectory H (fun τ => x (0, τ)) (fun τ => y (0, τ)) a b) :
    HasDerivAt (fun s => action H (fun τ => x (s, τ)) (fun τ => y (s, τ)) a b)
      (inner ℝ (y (0, b)) (fderiv ℝ x (0, b) (1, 0)) - inner ℝ (y (0, a)) (fderiv ℝ x (0, a) (1, 0))) 0 := by
  have dx : Differentiable ℝ x := hx.differentiable two_ne_zero
  have dy : Differentiable ℝ y := hy.differentiable two_ne_zero
  have hx1 : ContDiff ℝ 1 (fderiv ℝ x) := hx.fderiv_right (by norm_num)
  have dx1 : Differentiable ℝ (fderiv ℝ x) := hx1.differentiable one_ne_zero
  have hxt : ContDiff ℝ 1 (fun p => fderiv ℝ x p (0, 1)) := hx1.clm_apply contDiff_const
  have hxs : ContDiff ℝ 1 (fun p => fderiv ℝ x p (1, 0)) := hx1.clm_apply contDiff_const
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hx' : ContDiff ℝ 1 x := hx.of_le (by norm_num)
  let f : ℝ × ℝ → ℝ := fun p => inner ℝ (y p) (fderiv ℝ x p (0, 1)) - H (p.2, x p, y p)
  have hf : ContDiff ℝ 1 f :=
    (hy1.inner ℝ hxt).sub (hH.comp (contDiff_snd.prodMk (hx'.prodMk hy1)))
  have e1 : (fun s => action H (fun τ => x (s, τ)) (fun τ => y (s, τ)) a b) = fun s => ∫ t in a..b, f (s, t) := by
    funext s
    unfold action
    congr 1; funext τ
    rw [(dt dx s τ).deriv]
  have sw : ∀ p v w, fderiv ℝ (fun p => fderiv ℝ x p v) p w = fderiv ℝ (fderiv ℝ x) p w v := by
    intro p v w
    have := ((dx1 p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv
    rw [this]; simp
  have key : ∀ τ ∈ Set.uIcc a b, HasDerivAt (fun τ => inner ℝ (y (0, τ)) (fderiv ℝ x (0, τ) (1, 0)))
      (fderiv ℝ f (0, τ) (1, 0)) τ := by
    intro τ hτ
    have g1 := (dt dy 0 τ).inner ℝ (dt (hxs.differentiable one_ne_zero) 0 τ)
    have g2 := (ds dy 0 τ).inner ℝ (ds (hxt.differentiable one_ne_zero) 0 τ)
    have g3 : HasDerivAt (fun s => H (τ, x (s, τ), y (s, τ)))
        (fderiv ℝ H (τ, x (0, τ), y (0, τ)) (0, fderiv ℝ x (0, τ) (1, 0), fderiv ℝ y (0, τ) (1, 0))) 0 :=
      (hH.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) τ).prodMk ((ds dx 0 τ).prodMk (ds dy 0 τ)))
    have g4 := (ds (hf.differentiable one_ne_zero) 0 τ).unique (g2.sub g3)
    rw [g4]
    refine g1.congr_deriv ?_
    have h1 := h τ hτ (fderiv ℝ x (0, τ) (1, 0)) (fderiv ℝ y (0, τ) (1, 0))
    simp only at h1
    rw [(dt dx 0 τ).deriv, (dt dy 0 τ).deriv] at h1
    rw [h1, sw, sw]
    have h2 : fderiv ℝ (fderiv ℝ x) (0, τ) (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ x) (0, τ) (0, 1) (1, 0) :=
      (hx.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    rw [h2, real_inner_comm (fderiv ℝ y (0, τ) (1, 0))]
    ring
  rw [e1]
  have h3 := dint f hf a b
  have hc : Continuous (fun τ : ℝ => fderiv ℝ f (0, τ) (1, 0)) :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).clm_apply
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt key (hc.intervalIntegrable _ _)] at h3
  exact h3

end P3i

open OMA.S_mo_330524_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_330524_c2.main := by
  intro n H t X Y hH hXY hT
  constructor
  · intro j p v
    obtain ⟨hX, hY⟩ := hXY j
    let x : ℝ × ℝ → E n := fun q => X j (p.1 + q.1 • v.1, p.2 + q.1 • v.2, q.2)
    let y : ℝ × ℝ → E n := fun q => Y j (p.1 + q.1 • v.1, p.2 + q.1 • v.2, q.2)
    have hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => (p.1 + q.1 • v.1, p.2 + q.1 • v.2, q.2)) := by fun_prop
    have hx : ContDiff ℝ 2 x := hX.comp hc
    have hy : ContDiff ℝ 2 y := hY.comp hc
    have h0 := (hT j p.1 p.2).2.2
    have hv := P3i.var H hH x y hx hy (t j) (t (j + 1)) (by simpa [x, y] using h0)
    have hb : fderiv ℝ x (0, t (j + 1)) (1, 0) = v.1 := by
      have h1 := P3i.ds (hx.differentiable two_ne_zero) 0 (t (j + 1))
      have h2 : (fun s => x (s, t (j + 1))) = fun s => p.1 + s • v.1 := by
        funext s; exact (hT j _ _).1
      rw [h2] at h1
      have h3 : HasDerivAt (fun s : ℝ => p.1 + s • v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add p.1
      exact h1.unique h3
    have ha := P3i.ds (hx.differentiable two_ne_zero) 0 (t j)
    have hξ : HasDerivAt (fun s : ℝ => p.1 + s • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.1).const_add p.1
    have hη : HasDerivAt (fun s : ℝ => p.2 + s • v.2) v.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add p.2
    have hfin := (hη.inner ℝ (hξ.sub ha)).sub hv
    have y0 : y (0, t j) = p.2 := by simp [y, (hT j p.1 p.2).2.1]
    rw [hb, y0] at hfin
    unfold HasLineDerivAt
    refine HasDerivAt.congr_deriv (f := fun s : ℝ => genV H (X j) (Y j) (t j) (t (j + 1)) (p + s • v)) hfin ?_
    have ex : x (0, t j) = X j (p.1, p.2, t j) := by simp [x]
    have ey : y (0, t (j + 1)) = Y j (p.1, p.2, t (j + 1)) := by simp [y]
    simp only [Pi.sub_apply, ex, ey, zero_smul, add_zero, inner_sub_left, inner_sub_right]
    rw [real_inner_comm v.2 p.1, real_inner_comm v.2 (X j (p.1, p.2, t j))]
    ring
  · intro N x y
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [genV, inner_sub_right]
    ring
