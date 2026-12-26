import OMAStatements.S_mo_222966
import Mathlib

namespace OMA_H_S
open OMA.S_mo_222966 Complex Metric Set

theorem pos {z : ℂ} (hz : z ∈ disk) : 0 < (1 - z).re := by
  rw [disk, mem_ball_zero_iff] at hz
  have := re_le_norm z
  simp; linarith

theorem sq (z : ℂ) : root (1-z) ^ 2 = 1 - z := by
  unfold root
  exact Complex.cpow_ofNat_inv_pow _ 2

theorem sector {z : ℂ} (hz : z ∈ disk) :
    0 < (root (1-z)).re ∧ |(root (1-z)).im| < (root (1-z)).re := by
  have hp := pos hz
  have h0 : 0 ≤ (root (1-z)).re := by
    unfold root
    rw [Complex.cpow_inv_two_re]
    positivity
  have h := congrArg Complex.re (sq z)
  rw [pow_two, mul_re] at h
  have h2 : |(root (1-z)).im| < (root (1-z)).re := by
    apply abs_lt_of_sq_lt_sq _ h0
    nlinarith
  exact ⟨lt_of_le_of_lt (abs_nonneg _) h2, h2⟩

theorem nsq (z : ℂ) : ‖root (1-z)‖ ^ 2 = ‖1 - z‖ := by
  rw [← norm_pow, sq]

theorem nle {z : ℂ} (hz : z ∈ disk) : ‖root (1-z)‖ ≤ 3/2 := by
  have h1 := nsq z
  have h2 : ‖1 - z‖ ≤ 2 := by
    rw [disk, mem_ball_zero_iff] at hz
    have := norm_sub_le (1:ℂ) z
    rw [norm_one] at this; linarith
  nlinarith [norm_nonneg (root (1-z))]

theorem der {z : ℂ} (hz : z ∈ disk) :
    HasStrictDerivAt (fun z => root (1-z)) (-(1/(2 * root (1-z)))) z := by
  have hs : (1 - z) ∈ slitPlane := Or.inl (pos hz)
  have h := ((hasStrictDerivAt_id z).const_sub 1).cpow_const (c := (2⁻¹:ℂ)) hs
  unfold root
  refine h.congr_deriv ?_
  have hne : (1 - z) ≠ 0 := slitPlane_ne_zero hs
  have hr : root (1-z) ≠ 0 := by
    intro h0
    have := (sector hz).1
    rw [h0] at this; simp at this
  have hq := sq z
  unfold root at hr hq
  simp only [id]
  rw [cpow_sub _ _ hne, cpow_one]
  generalize (1 - z) ^ (2⁻¹:ℂ) = s at *
  rw [← hq]
  field_simp

theorem derc {z : ℂ} (hz : z ∈ disk) : HasStrictDerivAt chart (chartDeriv z) z := by
  have h := (hasStrictDerivAt_id z).sub
    ((((hasStrictDerivAt_id z).const_sub 1).mul (der hz)).div_const 8)
  refine h.congr_deriv ?_
  have hr : root (1-z) ≠ 0 := by
    intro h0
    have := (sector hz).1
    rw [h0] at this; simp at this
  have hq := sq z
  unfold chartDeriv
  simp only [id]
  generalize root (1 - z) = s at *
  rw [← hq]
  field_simp
  ring

theorem re1 {z : ℂ} (hz : z ∈ disk) : 1 ≤ ‖chartDeriv z‖ := by
  refine le_trans ?_ (re_le_norm _)
  have := (sector hz).1
  simp [chartDeriv, mul_re]
  linarith

theorem up {z : ℂ} (hz : z ∈ disk) : ‖chartDeriv z‖ ≤ 13/10 := by
  unfold chartDeriv
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_one, norm_mul]
  have : ‖(3/16:ℂ)‖ = 3/16 := by norm_num
  rw [this]
  linarith [nle hz]

theorem ne {z : ℂ} (hz : z ∈ disk) : chartDeriv z ≠ 0 := by
  intro h
  have := re1 hz
  rw [h, norm_zero] at this
  linarith

theorem inj : InjOn chart disk := by
  intro z hz w hw h
  have ha := sector hz
  have hb := sector hw
  have hz2 := sq z
  have hw2 := sq w
  unfold chart at h
  set a := root (1-z)
  set b := root (1-w)
  have e1 : z = 1 - a^2 := by rw [hz2]; ring
  have e2 : w = 1 - b^2 := by rw [hw2]; ring
  have key : (b - a) * (a + b + (a^2 + a*b + b^2)/8) = 0 := by
    rw [e1, e2] at h
    linear_combination h
  rcases mul_eq_zero.1 key with h1 | h1
  · rw [e1, e2, sub_eq_zero.1 h1]
  · exfalso
    have h2 := congrArg Complex.re h1
    have ea : (a + b + (a^2 + a*b + b^2)/8).re = a.re + b.re +
        ((a.re*a.re - a.im*a.im) + (a.re*b.re - a.im*b.im) + (b.re*b.re - b.im*b.im))/8 := by
      simp [pow_two, mul_re]
    rw [ea, zero_re] at h2
    have p := abs_lt.1 ha.2
    have q := abs_lt.1 hb.2
    have x1 : 0 ≤ a.re*a.re - a.im*a.im := by nlinarith
    have x2 : 0 ≤ b.re*b.re - b.im*b.im := by nlinarith
    have x3 : 0 ≤ a.re*b.re - a.im*b.im := by
      have := mul_le_mul ha.2.le hb.2.le (abs_nonneg _) ha.1.le
      rw [← abs_mul] at this
      linarith [le_abs_self (a.im*b.im)]
    linarith [ha.1, hb.1]

theorem hol {z w : ℂ} (hz : z ∈ disk) (hw : w ∈ disk) :
    ‖root (1-z) - root (1-w)‖ ≤ Real.sqrt ‖z-w‖ := by
  have ha := sector hz
  have hb := sector hw
  have hz2 := sq z
  have hw2 := sq w
  set a := root (1-z)
  set b := root (1-w)
  have h1 : ‖a - b‖ ≤ ‖a + b‖ := by
    have x3 : 0 ≤ a.re*b.re + a.im*b.im := by
      have := mul_le_mul ha.2.le hb.2.le (abs_nonneg _) ha.1.le
      rw [← abs_mul] at this
      linarith [neg_abs_le (a.im*b.im)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im]
    nlinarith
  apply Real.le_sqrt_of_sq_le
  have h2 : ‖a - b‖ * ‖a + b‖ = ‖z - w‖ := by
    rw [← norm_mul, show (a-b)*(a+b) = w - z by linear_combination hz2 - hw2, norm_sub_rev]
  rw [← h2, pow_two]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem dd {z : ℂ} (hz : z ∈ disk) :
    ‖deriv (deriv chart) z‖ = 3 / (32 * ‖root (1-z)‖) := by
  have h1 : deriv chart =ᶠ[nhds z] chartDeriv := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (derc hw).hasDerivAt.deriv
  rw [h1.deriv_eq]
  have h2 : HasDerivAt chartDeriv ((3/16:ℂ) * (-(1/(2 * root (1-z))))) z :=
    (((der hz).hasDerivAt).const_mul (3/16:ℂ)).const_add 1
  rw [h2.deriv, norm_mul (3/16:ℂ), norm_neg, norm_div (1:ℂ), norm_mul (2:ℂ), norm_one]
  have e1 : ‖(3/16:ℂ)‖ = 3/16 := by norm_num
  have e2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [e1, e2]
  ring

end OMA_H_S

open OMA.S_mo_222966 Metric Set OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_222966.main := by
  have hopen : IsOpen disk := isOpen_ball
  have hcont : ContinuousOn chart disk := fun z hz =>
    (derc hz).hasDerivAt.continuousAt.continuousWithinAt
  have hom : IsOpenMap (disk.restrict chart) := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨z, hz⟩
    have h1 := (derc hz).map_nhds_eq (ne hz)
    have h2 : Filter.map (Subtype.val : disk → ℂ) (nhds ⟨z, hz⟩) = nhds z :=
      hopen.isOpenEmbedding_subtypeVal.map_nhds_eq _
    have h3 : Filter.map (disk.restrict chart) (nhds ⟨z, hz⟩) = nhds (chart z) := by
      rw [← h1, ← h2, Filter.map_map]
      rfl
    exact h3.symm.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let e := OpenPartialHomeomorph.ofContinuousOpenRestrict
      (inj.toPartialEquiv chart disk) hcont hom hopen
    have han : AnalyticOnNhd ℂ chart disk :=
      DifferentiableOn.analyticOnNhd
        (fun z hz => (derc hz).hasDerivAt.differentiableAt.differentiableWithinAt) hopen
    refine ⟨e, rfl, rfl, rfl, han, ?_⟩
    have htar : IsOpen e.target := e.open_target
    have hd : DifferentiableOn ℂ e.symm e.target := by
      intro y hy
      have hs : e.symm y ∈ disk := e.map_target hy
      have := e.hasDerivAt_symm hy (ne hs) (derc hs).hasDerivAt
      exact this.differentiableAt.differentiableWithinAt
    intro y hy
    exact (hd.analyticOnNhd htar y hy).harmonicAt
  · intro z hz
    refine ⟨(derc hz).hasDerivAt, ?_, ?_⟩
    · unfold factor; nlinarith [re1 hz]
    · unfold factor; nlinarith [re1 hz, up hz]
  · intro z hz w hw
    have h := hol hz hw
    have h1 : ‖chartDeriv z - chartDeriv w‖ ≤ (3/16) * Real.sqrt ‖z-w‖ := by
      have : chartDeriv z - chartDeriv w = (3/16:ℂ) * (root (1-z) - root (1-w)) := by
        unfold chartDeriv; ring
      rw [this, norm_mul]
      have e1 : ‖(3/16:ℂ)‖ = 3/16 := by norm_num
      rw [e1]
      linarith
    have h2 : |factor z - factor w| ≤ Real.sqrt ‖z-w‖ := by
      unfold factor
      have h3 := le_trans (abs_norm_sub_norm_le _ _) h1
      rw [sq_sub_sq, abs_mul]
      have h4 : |‖chartDeriv z‖ + ‖chartDeriv w‖| ≤ 13/5 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [up hz, up hw]
      have := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
      linarith [Real.sqrt_nonneg ‖z-w‖]
    refine ⟨h1, h2, ?_⟩
    have f1 : 1 ≤ factor z := by unfold factor; nlinarith [re1 hz]
    have f2 : 1 ≤ factor w := by unfold factor; nlinarith [re1 hw]
    have p : 1 ≤ factor z * factor w := one_le_mul_of_one_le_of_one_le f1 f2
    rw [inv_sub_inv (by positivity) (by positivity), abs_div,
      abs_of_pos (lt_of_lt_of_le one_pos p), abs_sub_comm]
    refine le_trans (div_le_self (abs_nonneg _) p) ?_
    linarith [Real.sqrt_nonneg ‖z-w‖]
  · intro δ hδ z hz hd
    rw [dd hz]
    have h1 : Real.sqrt δ ≤ ‖root (1-z)‖ := by
      rw [Real.sqrt_le_left (norm_nonneg _), nsq]
      exact hd
    have h2 := Real.sqrt_pos.2 hδ
    rw [show (3/32:ℝ) / Real.sqrt δ = 3 / (32 * Real.sqrt δ) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  · intro r hr hr2
    intro z
    have hz : z ∈ disk := by
      rw [disk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith
    have hs : root (1-z) = (r:ℂ) := by
      have h1 := OMA_H_S.sq z
      have h2 : (1:ℂ) - z = (r:ℂ)^2 := by simp [z]
      rw [h2] at h1 ⊢
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      · exact h
      · exfalso
        have := (sector hz).1
        rw [h2, h] at this
        simp at this
        linarith
    refine ⟨hz, ?_, ?_⟩
    · have hc : chart z = ((1 - r^2 - r^3/8 : ℝ) : ℂ) := by
        unfold chart
        rw [hs]
        simp only [z]
        push_cast
        ring
      rw [hc, disk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have : r^3 < 1/8 := by
        have := pow_lt_pow_left₀ hr2 hr.le (n := 3) (by norm_num)
        linarith
      have : r^2 < 1/4 := by nlinarith
      have : 0 < r^3 := by positivity
      constructor <;> nlinarith
    · rw [dd hz, hs, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · intro B
    set r : ℝ := min (1/4) (3 / (32 * (|B|+1))) with hrdef
    have hr : 0 < r := lt_min (by norm_num) (by positivity)
    have hr4 : r ≤ 1/4 := min_le_left _ _
    have hz : ((1 - r^2 : ℝ) : ℂ) ∈ disk := by
      rw [disk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> nlinarith
    have hs : root (1-((1 - r^2 : ℝ) : ℂ)) = (r:ℂ) := by
      have h1 := OMA_H_S.sq ((1 - r^2 : ℝ) : ℂ)
      have h2 : (1:ℂ) - ((1 - r^2 : ℝ) : ℂ) = (r:ℂ)^2 := by push_cast; ring
      rw [h2] at h1 ⊢
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      · exact h
      · exfalso
        have := (sector hz).1
        rw [h2, h] at this
        simp at this
        linarith
    refine ⟨_, hz, ?_, ?_⟩
    · have hc : chart ((1 - r^2 : ℝ) : ℂ) = ((1 - r^2 - r^3/8 : ℝ) : ℂ) := by
        unfold chart
        rw [hs]
        push_cast
        ring
      rw [hc, disk, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have : r^3 ≤ 1/64 := by
        have := pow_le_pow_left₀ hr.le hr4 3
        linarith
      have : r^2 ≤ 1/16 := by nlinarith
      have : 0 < r^3 := by positivity
      constructor <;> nlinarith
    · rw [dd hz, hs, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have h1 : r * (32 * (|B|+1)) ≤ 3 := by
        rw [← le_div_iff₀ (by positivity)]
        exact min_le_right _ _
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [le_abs_self B]
