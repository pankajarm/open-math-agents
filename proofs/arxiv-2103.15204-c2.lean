import OMAStatements.S_arxiv_2103_15204_c2
import Mathlib

namespace W210315204
open OMA.S_arxiv_2103_15204_c2

/-- mode zero -/
private lemma zero_mode {T r s : ℝ} (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) :
    (r + s) / (r * s * T) ∈ positiveEigenvalues T r s := by
  refine ⟨by positivity, 0, fun t => 1 + (-((r + s) / (r * s * T) * r)) * t, fun _ => -((r + s) / (r * s * T) * r),
    ⟨0, by simp⟩, fun t => ?_, fun t => ?_, by simp, ?_⟩
  · simpa using ((hasDerivAt_id t).const_mul (-((r + s) / (r * s * T) * r))).const_add 1
  · simpa using hasDerivAt_const t (-((r + s) / (r * s * T) * r))
  · field_simp
    ring

/-- mode one -/
private lemma one_mode {T r s x : ℝ} (hx : 0 < x)
    (h : Real.sinh T - x * (r + s) * Real.cosh T + x ^ 2 * (r * s) * Real.sinh T = 0) :
    x ∈ positiveEigenvalues T r s := by
  refine ⟨hx, 1, fun t => Real.cosh t - x * r * Real.sinh t, fun t => Real.sinh t - x * r * Real.cosh t,
    ⟨0, by simp⟩, fun t => ?_, fun t => ?_, by simp, ?_⟩
  · exact (Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).const_mul _)
  · have h := (Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).const_mul (x * r))
    exact h.congr_deriv (by push_cast; ring)
  · linear_combination h

/-- every positive eigenvalue is the mode zero one or satisfies the mode one inequality -/
private lemma dich {T r s x : ℝ} (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) (h : x ∈ positiveEigenvalues T r s) :
    x * (r * s * T) = r + s ∨ ∃ y, 0 < y ∧ y ≤ x ∧
      Real.sinh T - y * (r + s) * Real.cosh T + y ^ 2 * (r * s) * Real.sinh T ≤ 0 := by
  obtain ⟨hx, n, a, a', ⟨t0, ht0⟩, h1, h2, h3, h4⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    have c1 : ∀ t, a' t = a' 0 := fun t => is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt)
      (fun t => by rw [(h2 t).deriv]; simp) t 0
    have c2 : ∀ t, a t - a' 0 * t = a 0 := fun t => by
      have := is_const_of_deriv_eq_zero (f := fun t => a t - a' 0 * t)
        (fun t => ((h1 t).sub ((hasDerivAt_id t).const_mul (a' 0))).differentiableAt)
        (fun t => by
          have := ((h1 t).sub ((hasDerivAt_id t).const_mul (a' 0))).deriv
          simp only [c1 t, mul_one, sub_self] at this
          exact this) t 0
      simpa using this
    have h0 : a 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, neg_eq_zero] at h3
      have := c2 t0
      rw [h3, h0] at this
      exact ht0 (by linarith)
    rw [c1 T] at h4
    have e := c2 T
    have e2 : a T = a 0 + a' 0 * T := by linarith
    rw [e2] at h4
    have e3 : a' 0 = -(x * r * a 0) := by linarith
    rw [e3] at h4
    apply mul_left_cancel₀ (mul_ne_zero hx.ne' h0)
    linear_combination h4
  · right
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have dc : ∀ t : ℝ, HasDerivAt (fun t => Real.cosh (n * t)) (n * Real.sinh (n * t)) t := fun t => by
      have := (Real.hasDerivAt_cosh (n * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))
      simpa [mul_comm, Function.comp_def] using this
    have ds : ∀ t : ℝ, HasDerivAt (fun t => Real.sinh (n * t)) (n * Real.cosh (n * t)) t := fun t => by
      have := (Real.hasDerivAt_sinh (n * t)).comp t ((hasDerivAt_id t).const_mul (n : ℝ))
      simpa [mul_comm, Function.comp_def] using this
    have i1 : ∀ t, n * a t * Real.cosh (n * t) - a' t * Real.sinh (n * t) = n * a 0 := fun t => by
      have hd : ∀ t, HasDerivAt (fun t => n * a t * Real.cosh (n * t) - a' t * Real.sinh (n * t)) 0 t := fun t => by
        have h := (((h1 t).const_mul (n : ℝ)).mul (dc t)).sub ((h2 t).mul (ds t))
        exact h.congr_deriv (by ring)
      have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
      simpa using this
    have i2 : ∀ t, a' t * Real.cosh (n * t) - n * a t * Real.sinh (n * t) = a' 0 := fun t => by
      have hd : ∀ t, HasDerivAt (fun t => a' t * Real.cosh (n * t) - n * a t * Real.sinh (n * t)) 0 t := fun t => by
        have h := ((h2 t).mul (dc t)).sub (((h1 t).const_mul (n : ℝ)).mul (ds t))
        exact h.congr_deriv (by ring)
      have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
      simpa using this
    have j1 : ∀ t, n * a t = n * a 0 * Real.cosh (n * t) + a' 0 * Real.sinh (n * t) := fun t => by
      linear_combination Real.cosh (n * t) * i1 t + Real.sinh (n * t) * i2 t - n * a t * Real.cosh_sq_sub_sinh_sq (n * t)
    have j2 : ∀ t, a' t = n * a 0 * Real.sinh (n * t) + a' 0 * Real.cosh (n * t) := fun t => by
      linear_combination Real.sinh (n * t) * i1 t + Real.cosh (n * t) * i2 t - a' t * Real.cosh_sq_sub_sinh_sq (n * t)
    have e3 : a' 0 = -(x * r * a 0) := by linarith
    have h0 : a 0 ≠ 0 := by
      intro h0
      have := j1 t0
      rw [e3, h0] at this
      have h5 : (n : ℝ) * a t0 = 0 := by rw [this]; ring
      exact (mul_ne_zero hn'.ne' ht0) h5
    have key : (n : ℝ) ^ 2 * Real.sinh (n * T) - n * x * (r + s) * Real.cosh (n * T) +
        x ^ 2 * (r * s) * Real.sinh (n * T) = 0 := by
      apply mul_left_cancel₀ h0
      have h5 : (n : ℝ) * a' T = x * s * (n * a T) := by rw [h4]; ring
      rw [j1 T, j2 T, e3] at h5
      linear_combination h5
    have hS : 0 < Real.sinh (n * T) := Real.sinh_pos_iff.2 (by positivity)
    have hS1 : 0 < Real.sinh T := Real.sinh_pos_iff.2 hT
    have hmono : Real.cosh (n * T) * Real.sinh T ≤ Real.cosh T * Real.sinh (n * T) := by
      have : 0 ≤ Real.sinh (n * T - T) := Real.sinh_nonneg_iff.2 (by nlinarith)
      rw [Real.sinh_sub] at this
      linarith
    refine ⟨x / n, by positivity, div_le_self hx.le hn1, ?_⟩
    have k1 : ((n : ℝ) ^ 2 * Real.sinh (n * T)) *
        (Real.sinh T - x / n * (r + s) * Real.cosh T + (x / n) ^ 2 * (r * s) * Real.sinh T) =
        n * x * (r + s) * (Real.cosh (n * T) * Real.sinh T - Real.cosh T * Real.sinh (n * T)) := by
      field_simp
      linear_combination Real.sinh T * key
    have k2 : n * x * (r + s) * (Real.cosh (n * T) * Real.sinh T - Real.cosh T * Real.sinh (n * T)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    rw [← k1] at k2
    exact nonpos_of_mul_nonpos_right k2 (by positivity)

/-- facts about the critical value -/
private lemma crit {q T : ℝ} (hq : 0 < q) (h : IsCriticalLength q T) :
    Real.sinh T - (1 + q) ^ 2 / (q * T) * Real.cosh T +
      ((1 + q) ^ 2 / (q * T)) ^ 2 * (q / (1 + q) ^ 2) * Real.sinh T = 0 ∧
    2 * ((1 + q) ^ 2 / (q * T)) * (q / (1 + q) ^ 2) * Real.sinh T ≤ Real.cosh T := by
  obtain ⟨hT, h⟩ := h
  have hS : 0 < Real.sinh T := Real.sinh_pos_iff.2 hT
  have hC := Real.cosh_pos T
  set c := Real.cosh T / Real.sinh T with hc
  have hc1 : 1 < c := by rw [hc, one_lt_div hS]; exact Real.sinh_lt_cosh T
  have h4 : 4 * q / (1 + q) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (1 - q)]
  set R := √(c ^ 2 - 4 * q / (1 + q) ^ 2) with hR
  have hR2 : R ^ 2 = c ^ 2 - 4 * q / (1 + q) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hcS : Real.cosh T = c * Real.sinh T := by rw [hc]; field_simp
  have hcR : 0 < c + R := by linarith
  have hL : (1 + q) ^ 2 / (q * T) = 2 / (c + R) := by
    rw [h]; field_simp
  have hs : q / (1 + q) ^ 2 = (c ^ 2 - R ^ 2) / 4 := by rw [hR2]; ring
  rw [hL, hs, hcS]
  constructor
  · field_simp
    ring
  · have : 2 * (2 / (c + R)) * ((c ^ 2 - R ^ 2) / 4) = c - R := by field_simp; ring
    rw [this]
    nlinarith

private lemma least {q T r s : ℝ} (hq : 0 < q) (h : IsCriticalLength q T) (hr : 0 < r) (hs : 0 < s)
    (he : (r + s) ^ 2 * q = (1 + q) ^ 2 * (r * s)) :
    IsLeast (positiveEigenvalues T r s) ((1 + q) ^ 2 / (q * T) / (r + s)) := by
  have hT := h.1
  obtain ⟨c1, c2⟩ := crit hq h
  have hS : 0 < Real.sinh T := Real.sinh_pos_iff.2 hT
  have e1 : (1 + q) ^ 2 / (q * T) / (r + s) = (r + s) / (r * s * T) := by
    field_simp
    linear_combination -he
  have e2 : q / (1 + q) ^ 2 = r * s / (r + s) ^ 2 := by
    field_simp
    linear_combination he
  constructor
  · rw [e1]; exact zero_mode hT hr hs
  · intro x hx
    rcases dich hT hr hs hx with hz | ⟨y, hy, hyx, hle⟩
    · rw [e1, div_le_iff₀ (by positivity), hz]
    · refine le_trans ?_ hyx
      set L := (1 + q) ^ 2 / (q * T) with hL
      rw [e2] at c1 c2
      rw [div_le_iff₀ (by positivity)]
      by_contra hlt
      push Not at hlt
      set z := y * (r + s) with hz
      have hzz : y ^ 2 * (r * s) = z ^ 2 * (r * s / (r + s) ^ 2) := by rw [hz]; field_simp
      rw [hzz] at hle
      have hpos : 0 < r * s / (r + s) ^ 2 := by positivity
      have f : (L - z) * (Real.cosh T - (z + L) * (r * s / (r + s) ^ 2) * Real.sinh T) ≤ 0 := by
        linear_combination hle - c1
      have g : 0 < Real.cosh T - (z + L) * (r * s / (r + s) ^ 2) * Real.sinh T := by
        have := mul_pos (mul_pos (sub_pos.2 hlt) hpos) hS
        nlinarith
      have := mul_pos (sub_pos.2 hlt) g
      linarith

private lemma smaller {q T r s : ℝ} (hq : 0 < q) (h : IsCriticalLength q T) (hr : 0 < r) (hs : 0 < s)
    (he : (r + s) ^ 2 * q ≠ (1 + q) ^ 2 * (r * s)) :
    ∃ x ∈ positiveEigenvalues T r s, x * (r + s) < (1 + q) ^ 2 / (q * T) := by
  have hT := h.1
  obtain ⟨c1, -⟩ := crit hq h
  have hS : 0 < Real.sinh T := Real.sinh_pos_iff.2 hT
  rcases lt_or_gt_of_ne he with hlt | hgt
  · refine ⟨_, zero_mode hT hr hs, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hlt hT]
  · set L := (1 + q) ^ 2 / (q * T) with hL
    have hLpos : 0 < L := by positivity
    let F : ℝ → ℝ := fun x => Real.sinh T - x * (r + s) * Real.cosh T + x ^ 2 * (r * s) * Real.sinh T
    have hF : Continuous F := by fun_prop
    have hb : F (L / (r + s)) < 0 := by
      have e : F (L / (r + s)) = L ^ 2 * Real.sinh T * (r * s / (r + s) ^ 2 - q / (1 + q) ^ 2) := by
        have : F (L / (r + s)) = Real.sinh T - L * Real.cosh T + L ^ 2 * (r * s / (r + s) ^ 2) * Real.sinh T := by
          simp only [F]; field_simp
        rw [this]; linear_combination c1
      rw [e]
      refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 ?_)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h0 : 0 < F 0 := by simpa [F] using hS
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ L / (r + s)) hF.continuousOn ⟨hb.le, h0.le⟩
    have hx1 : x ≠ 0 := by rintro rfl; exact h0.ne' hx0
    have hx2 : x ≠ L / (r + s) := by rintro rfl; exact hb.ne hx0
    exact ⟨x, one_mode (lt_of_le_of_ne hx.1 hx1.symm) hx0, (lt_div_iff₀ (by positivity)).1 (lt_of_le_of_ne hx.2 hx2)⟩

private lemma ratio {q r s : ℝ} : (r + s) ^ 2 * q = (1 + q) ^ 2 * (r * s) ↔ (r = q * s ∨ s = q * r) := by
  constructor
  · intro h
    have : (r - q * s) * (s - q * r) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

end W210315204

open OMA.S_arxiv_2103_15204_c2 W210315204 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15204_c2.main := by
  intro q T hq h r s hr hs
  have hrs : 0 < r + s := by positivity
  have hE : (r + s) ^ 2 * q = (1 + q) ^ 2 * (r * s) → normalizedFirst T r s = (1 + q) ^ 2 / (q * T) := fun he => by
    rw [normalizedFirst, (least hq h hr hs he).csInf_eq, div_mul_cancel₀ _ hrs.ne']
  have hN : (r + s) ^ 2 * q ≠ (1 + q) ^ 2 * (r * s) → normalizedFirst T r s < (1 + q) ^ 2 / (q * T) := fun he => by
    obtain ⟨x, hx, hlt⟩ := smaller hq h hr hs he
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (csInf_le ⟨0, fun y hy => hy.1.le⟩ hx) hrs.le) hlt
  refine ⟨?_, ⟨fun h1 => ?_, fun h1 => hE (ratio.2 h1)⟩, fun h1 => least hq h hr hs (ratio.2 h1)⟩
  · by_cases he : (r + s) ^ 2 * q = (1 + q) ^ 2 * (r * s)
    · exact (hE he).le
    · exact (hN he).le
  · by_contra h2
    exact (hN fun he => h2 (ratio.1 he)).ne h1
