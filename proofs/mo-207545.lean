import OMAStatements.S_mo_207545
import Mathlib

namespace OMA_H_S

open OMA.S_mo_207545

lemma max_dd (f : ℝ → ℝ) (x : ℝ) (hf : ContDiff ℝ 2 f) (h : IsLocalMax f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra hc
  push Not at hc
  have h1 : deriv f x = 0 := h.deriv_eq_zero
  have hmin : IsLocalMin f x :=
    isLocalMin_of_deriv_deriv_pos hc h1 hf.continuous.continuousAt
  have heq : f =ᶠ[nhds x] fun _ => f x := by
    filter_upwards [h, hmin] with y a b
    exact le_antisymm a b
  have h2 : deriv f =ᶠ[nhds x] fun _ => (0:ℝ) := by
    have := heq.deriv
    simpa using this
  have h3 := h2.deriv_eq
  simp at h3
  linarith

lemma d_sq (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => t^2 + c) s) x = 2 := by
  have : (fun s => deriv (fun t : ℝ => t^2 + c) s) = fun s => 2 * s := by
    funext s; simp
  rw [this]; simp [deriv_const_mul_field]

lemma d_sq' (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => c + t^2) s) x = 2 := by
  simp_rw [add_comm c]; exact d_sq c x

lemma d_neg (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => -(t^2 + c)) s) x = -2 := by
  have : (fun s => deriv (fun t : ℝ => -(t^2 + c)) s) = fun s => (-2) * s := by
    funext s; rw [deriv.fun_neg]; simp
  rw [this]; simp [deriv_const_mul_field]

lemma d_neg' (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => -(c + t^2)) s) x = -2 := by
  simp_rw [add_comm c]; exact d_neg c x

lemma d_q (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => (t^2 + c)^2) s) x = 12 * x^2 + 4 * c := by
  have : (fun s => deriv (fun t : ℝ => (t^2 + c)^2) s) = fun s => 4 * s^3 + (4*c) * s := by
    funext s
    have h : HasDerivAt (fun t : ℝ => (t^2 + c)^2) (2 * (s^2+c)^1 * (2 * s^1)) s :=
      ((hasDerivAt_pow 2 s).add_const c).pow 2
    rw [h.deriv]; ring
  rw [this]
  have h : HasDerivAt (fun s : ℝ => 4 * s^3 + (4*c) * s) (4 * (3 * x^2) + (4*c) * 1) x :=
    ((hasDerivAt_pow 3 x).const_mul 4).add ((hasDerivAt_id x).const_mul (4*c))
  rw [h.deriv]; ring

lemma d_q' (c : ℝ) (x : ℝ) : deriv (fun s => deriv (fun t => (c + t^2)^2) s) x = 12 * x^2 + 4 * c := by
  simp_rw [add_comm c]; exact d_q c x

lemma sq2 (a b : ℝ) : a^2 + b^2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : a^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b^2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 ha, pow_eq_zero_iff two_ne_zero |>.1 hb⟩
  · rintro ⟨rfl, rfl⟩; ring

end OMA_H_S

open OMA.S_mo_207545 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_207545.main := by
  have P1 : ∀ (F : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ), ContDiff ℝ 2 (fun t => F t y₀) → ContDiff ℝ 2 (fun t => F x₀ t) → IsLocalMax (fun t => F t y₀) x₀ → IsLocalMax (fun t => F x₀ t) y₀ → lap2 F x₀ y₀ / 4 ≤ 0 := by
    intro F x y h1 h2 m1 m2
    have a := max_dd _ _ h1 m1
    have b := max_dd _ _ h2 m2
    unfold lap2
    unfold deriv at a b ⊢
    linarith
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro F h
    constructor
    · rintro x y ⟨m1, m2⟩
      have := P1 F x y (h x y).1 (h x y).2.1 m1 m2
      linarith [(h x y).2.2]
    · ext p
      have := (h p.1 p.2).2.2
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro e; rw [e] at this; simp at this
  · intro n H A hH hA
    have hd : (Matrix.conjTranspose A * H * A).det = star A.det * H.det * A.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hA0 : A.det ≠ 0 := hA.ne_zero
    refine ⟨Matrix.isHermitian_conjTranspose_mul_mul A hH, hd, ?_, ?_⟩
    · rw [hd]; simp [hA0]
    · constructor
      · intro e
        have u : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hA
        have u' : IsUnit (Matrix.conjTranspose A) := by
          rw [← Matrix.star_eq_conjTranspose]; exact u.star
        have e1 := u.mul_left_eq_zero.1 e
        exact u'.mul_right_eq_zero.1 e1
      · rintro rfl; simp
  · intro x1 y1 x2 y2
    have Q : ∀ x y : ℝ, lap2 (fun a b => (a ^ 2 + b ^ 2) ^ 2) x y / 4 = 4 * (x ^ 2 + y ^ 2) := by
      intro x y
      unfold lap2
      rw [d_q, d_q']; ring
    refine ⟨?_, ?_, Q _ _, ?_, ?_⟩
    · unfold lap2; rw [d_sq, d_sq']; norm_num
    · unfold lap2; rw [d_neg, d_neg']; norm_num
    · rw [Q, Q]
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq2, and_assoc]
    · simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq2]
