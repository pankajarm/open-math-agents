import OMAStatements.S_mo_71455
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X213h

/-- First derivative of `(c - t^2) / ((t - a)^2 + k)`. -/
noncomputable def f1 (c a k t : ℝ) : ℝ :=
  (-2 * t * ((t - a) ^ 2 + k) - 2 * (t - a) * (c - t ^ 2)) / ((t - a) ^ 2 + k) ^ 2

/-- Second derivative of `(c - t^2) / ((t - a)^2 + k)`. -/
noncomputable def f2 (c a k t : ℝ) : ℝ :=
  ((-2 * ((t - a) ^ 2 + k) - 2 * (c - t ^ 2)) * ((t - a) ^ 2 + k) -
    4 * (t - a) * (-2 * t * ((t - a) ^ 2 + k) - 2 * (t - a) * (c - t ^ 2))) /
    ((t - a) ^ 2 + k) ^ 3

theorem hd1 (c a k t : ℝ) (h : (t - a) ^ 2 + k ≠ 0) :
    HasDerivAt (fun t => (c - t ^ 2) / ((t - a) ^ 2 + k)) (f1 c a k t) t := by
  have hN : HasDerivAt (fun t : ℝ => c - t ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1) * 1) t :=
    (hasDerivAt_const t c).sub ((hasDerivAt_id t).pow 2)
  have hD : HasDerivAt (fun t : ℝ => (t - a) ^ 2 + k) ((2 : ℕ) * (t - a) ^ (2 - 1) * (1 - 0)) t :=
    (((hasDerivAt_id t).sub (hasDerivAt_const t a)).pow 2).add_const k
  refine (hN.div hD h).congr_deriv ?_
  unfold f1
  field_simp
  ring

theorem hd2 (c a k t : ℝ) (h : (t - a) ^ 2 + k ≠ 0) :
    HasDerivAt (f1 c a k) (f2 c a k t) t := by
  have hM : HasDerivAt (fun t : ℝ => -2 * t * ((t - a) ^ 2 + k) - 2 * (t - a) * (c - t ^ 2))
      (-2 * ((t - a) ^ 2 + k) - 2 * (c - t ^ 2)) t := by
    have := ((((hasDerivAt_id t).const_mul (-2)).mul
      ((((hasDerivAt_id t).sub (hasDerivAt_const t a)).pow 2).add_const k)).sub
      ((((hasDerivAt_id t).sub (hasDerivAt_const t a)).const_mul 2).mul
        ((hasDerivAt_const t c).sub ((hasDerivAt_id t).pow 2))))
    refine this.congr_deriv ?_
    simp only [id, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
    push_cast
    ring
  have hD : HasDerivAt (fun t : ℝ => ((t - a) ^ 2 + k) ^ 2)
      ((2 : ℕ) * ((t - a) ^ 2 + k) ^ (2 - 1) * ((2 : ℕ) * (t - a) ^ (2 - 1) * (1 - 0))) t :=
    ((((hasDerivAt_id t).sub (hasDerivAt_const t a)).pow 2).add_const k).pow 2
  refine (hM.div hD (pow_ne_zero 2 h)).congr_deriv ?_
  unfold f2
  field_simp
  ring

theorem dd (c a k x : ℝ) (h : (x - a) ^ 2 + k ≠ 0) :
    deriv (fun s => deriv (fun t => (c - t ^ 2) / ((t - a) ^ 2 + k)) s) x = f2 c a k x := by
  have hev : (fun s => deriv (fun t => (c - t ^ 2) / ((t - a) ^ 2 + k)) s) =ᶠ[𝓝 x] f1 c a k := by
    have ho : IsOpen {s : ℝ | (s - a) ^ 2 + k ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds h] with s hs
    exact (hd1 c a k s hs).deriv
  rw [hev.deriv_eq]
  exact (hd2 c a k x h).deriv

end OMA.X213h

theorem OMA.solution : type_of% @OMA.S_mo_71455.main := by
  refine ⟨?_, ?_⟩
  · intro a b x y hab hne
    have hpos : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := by
      intro h0
      apply hne
      have h1 : (x - a) ^ 2 = 0 := by nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]
      have h2 : (y - b) ^ 2 = 0 := by nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]
      simp only [pow_eq_zero_iff two_ne_zero, sub_eq_zero] at h1 h2
      rw [h1, h2]
    have e1 : (fun t => OMA.S_mo_71455.poissonKernel a b t y) =
        fun t => (a ^ 2 + b ^ 2 - y ^ 2 - t ^ 2) / ((t - a) ^ 2 + (y - b) ^ 2) := by
      funext t
      simp only [OMA.S_mo_71455.poissonKernel]
      rw [hab]; ring
    have e2 : (fun t => OMA.S_mo_71455.poissonKernel a b x t) =
        fun t => (a ^ 2 + b ^ 2 - x ^ 2 - t ^ 2) / ((t - b) ^ 2 + (x - a) ^ 2) := by
      funext t
      simp only [OMA.S_mo_71455.poissonKernel]
      rw [hab]; ring
    rw [e1, e2, OMA.X213h.dd _ _ _ _ hpos,
      OMA.X213h.dd _ _ _ _ (by rw [add_comm]; exact hpos)]
    unfold OMA.X213h.f2
    have hpos' : (y - b) ^ 2 + (x - a) ^ 2 ≠ 0 := by rw [add_comm]; exact hpos
    field_simp
    ring
  · intro w u hw hu
    have hden : 1 - star w * u = u * star (u - w) := by
      have : u * star u = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
      rw [star_sub, mul_sub, this, mul_comm]
    have hne : u - w ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, hu] at hw
      exact lt_irrefl _ hw
    rw [hden, norm_div, norm_mul, hu, norm_star, one_mul, div_self (norm_ne_zero_iff.2 hne)]
