import OMAStatements.S_arxiv_2407_01341_c2
import Mathlib

namespace W03Gap

open Real

theorem ident (s h : ℝ) (ch : cos h ≠ 0) (c1 : cos (s - h) ≠ 0) (c2 : cos (s + h) ≠ 0) :
    tan (s + h) - tan (s - h) - 2 * tan h =
      2 * sin h * sin s ^ 2 / (cos h * cos (s - h) * cos (s + h)) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  rw [eq_div_iff (by simp [ch, c1, c2])]
  field_simp
  rw [sin_add, sin_sub, cos_add, cos_sub]
  ring_nf
  linear_combination (2 * sin s ^ 2 * sin h) * sin_sq_add_cos_sq h

theorem cpos (x : ℝ) (h1 : -(π / 2) < x) (h2 : x < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨h1, h2⟩

theorem ineq (x y : ℝ) (hx : -(π / 2) < x) (hxy : x < y) (hy : y < π / 2) :
    2 * tan ((y - x) / 2) ≤ tan y - tan x ∧
      (2 * tan ((y - x) / 2) = tan y - tan x ↔ x + y = 0) := by
  set s := (x + y) / 2 with hs
  set h := (y - x) / 2 with hh
  have ex : x = s - h := by rw [hs, hh]; ring
  have ey : y = s + h := by rw [hs, hh]; ring
  have chp : 0 < cos h := cpos h (by rw [hh]; linarith [pi_pos]) (by rw [hh]; linarith)
  have shp : 0 < sin h := sin_pos_of_pos_of_lt_pi (by rw [hh]; linarith) (by rw [hh]; linarith)
  have cxp : 0 < cos x := cpos x hx (by linarith)
  have cyp : 0 < cos y := cpos y (by linarith) hy
  have key := ident s h chp.ne' (by rw [← ex]; exact cxp.ne') (by rw [← ey]; exact cyp.ne')
  rw [← ex, ← ey] at key
  have hden : 0 < cos h * cos x * cos y := by positivity
  have hnn : 0 ≤ 2 * sin h * sin s ^ 2 / (cos h * cos x * cos y) := by positivity
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : 2 * sin h * sin s ^ 2 / (cos h * cos x * cos y) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have : sin s ^ 2 = 0 := by
        rcases mul_eq_zero.mp h0 with h3 | h3
        · nlinarith
        · exact h3
      have hs0 : sin s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have := (sin_eq_zero_iff_of_lt_of_lt (by rw [hs]; linarith [pi_pos])
        (by rw [hs]; linarith [pi_pos])).mp hs0
      rw [hs] at this
      linarith
    · linarith
  · intro hxy0
    have hs0 : s = 0 := by rw [hs, hxy0]; simp
    rw [hs0, sin_zero] at key
    simp at key
    linarith

theorem dcos2 : deriv (fun t : ℝ => cos t ^ 2) = fun t => -(2 * sin t * cos t) := by
  funext t
  have h : HasDerivAt (fun t : ℝ => cos t ^ 2) ((2 : ℕ) * cos t ^ (2 - 1) * -sin t) t :=
    (hasDerivAt_cos t).pow 2
  rw [h.deriv]
  simp; ring

theorem d2cos2 (x : ℝ) : deriv (deriv (fun t : ℝ => cos t ^ 2)) x = 2 * sin x ^ 2 - 2 * cos x ^ 2 := by
  rw [dcos2]
  have h : HasDerivAt (fun t : ℝ => -(2 * (sin t * cos t)))
      (-(2 * (cos x * cos x + sin x * -sin x))) x :=
    (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).const_mul 2).neg
  have e : (fun t => -(2 * sin t * cos t)) = fun t => -(2 * (sin t * cos t)) := by
    funext t; ring
  rw [e, h.deriv]
  ring

theorem eig (x : ℝ) (hx1 : -(π / 2) < x) (hx2 : x < π / 2) :
    -(deriv (deriv OMA.S_arxiv_2407_01341_c2.u) x) + 2 * tan x ^ 2 * OMA.S_arxiv_2407_01341_c2.u x
        = 2 * OMA.S_arxiv_2407_01341_c2.u x ∧
    -(deriv (deriv OMA.S_arxiv_2407_01341_c2.u) x) + 2 * (1 + tan x ^ 2) * OMA.S_arxiv_2407_01341_c2.u x
        = 4 * OMA.S_arxiv_2407_01341_c2.u x ∧
    -(deriv (deriv OMA.S_arxiv_2407_01341_c2.u) x) + (1 + 2 * tan x ^ 2) * OMA.S_arxiv_2407_01341_c2.u x
        = 3 * OMA.S_arxiv_2407_01341_c2.u x := by
  have hu : OMA.S_arxiv_2407_01341_c2.u = fun t : ℝ => cos t ^ 2 := rfl
  have cx : cos x ≠ 0 := (cpos x hx1 hx2).ne'
  have tt : tan x ^ 2 * cos x ^ 2 = sin x ^ 2 := by
    rw [tan_eq_sin_div_cos]; field_simp
  rw [hu, d2cos2]
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination 2 * tt

end W03Gap

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_01341_c2.main :=
  ⟨fun x y hx hxy hy => W03Gap.ineq x y hx hxy hy, fun x hx1 hx2 => W03Gap.eig x hx1 hx2⟩
