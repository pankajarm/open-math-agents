import OMAStatements.S_arxiv_2505_21028_c2
import Mathlib

namespace KB0P2505

open OMA.S_arxiv_2505_21028_c2

theorem speed_deriv (x₁ y₁ : ℝ → ℝ) (x₂ y₂ t : ℝ) (hx : HasDerivAt x₁ x₂ t)
    (hy : HasDerivAt y₁ y₂ t) (hreg : x₁ t ^ 2 + y₁ t ^ 2 ≠ 0) :
    HasDerivAt (speed x₁ y₁)
      ((2 * x₁ t * x₂ + 2 * y₁ t * y₂) / (2 * Real.sqrt (x₁ t ^ 2 + y₁ t ^ 2))) t := by
  have hq : HasDerivAt (fun s => x₁ s ^ 2 + y₁ s ^ 2) (2 * x₁ t * x₂ + 2 * y₁ t * y₂) t := by
    have h := (hx.pow 2).add (hy.pow 2)
    exact h.congr_deriv (by norm_num)
  exact hq.sqrt hreg

theorem alg (a b a2 b2 d r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = a ^ 2 + b ^ 2) :
    a - d * ((b2 * r - b * ((2 * a * a2 + 2 * b * b2) / (2 * r))) / r ^ 2) =
      (1 - d * ((a * b2 - b * a2) / r ^ 3)) * a ∧
    b + d * ((a2 * r - a * ((2 * a * a2 + 2 * b * b2) / (2 * r))) / r ^ 2) =
      (1 - d * ((a * b2 - b * a2) / r ^ 3)) * b := by
  have hr0 : r ≠ 0 := hr.ne'
  constructor
  · field_simp
    linear_combination (-(d * b2)) * hr2
  · field_simp
    linear_combination (d * a2) * hr2

end KB0P2505

open OMA.S_arxiv_2505_21028_c2 KB0P2505 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21028_c2.main := by
  intro x y x₁ y₁ x₂ y₂ d t hx hy hx1 hy1 hreg
  have hpos : 0 < x₁ t ^ 2 + y₁ t ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hreg)
  set r := Real.sqrt (x₁ t ^ 2 + y₁ t ^ 2) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = x₁ t ^ 2 + y₁ t ^ 2 := Real.sq_sqrt hpos.le
  have hsp := speed_deriv x₁ y₁ x₂ y₂ t hx1 hy1 hreg
  have hspt : speed x₁ y₁ t = r := rfl
  have hsp0 : speed x₁ y₁ t ≠ 0 := by rw [hspt]; exact hr.ne'
  obtain ⟨e1, e2⟩ := alg (x₁ t) (y₁ t) x₂ y₂ d r hr hr2
  have hκ : curvature x₁ y₁ x₂ y₂ t = (x₁ t * y₂ - y₁ t * x₂) / r ^ 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := hx.sub ((hy1.div hsp hsp0).const_mul d)
    rw [hspt, ← hrdef] at h
    have hf : offsetX x x₁ y₁ d = (x - fun s => d * (y₁ / speed x₁ y₁) s) := by
      funext s; simp [offsetX, mul_div_assoc]
    rw [hκ, ← e1, hf]
    exact h
  · have h := hy.add ((hx1.div hsp hsp0).const_mul d)
    rw [hspt, ← hrdef] at h
    have hf : offsetY y x₁ y₁ d = (y + fun s => d * (x₁ / speed x₁ y₁) s) := by
      funext s; simp [offsetY, mul_div_assoc]
    rw [hκ, ← e2, hf]
    exact h
  · constructor
    · rintro ⟨h1, h2⟩
      by_contra hne
      have hc : 1 - d * curvature x₁ y₁ x₂ y₂ t ≠ 0 := fun h => hne (by linarith)
      have ha : x₁ t = 0 := (mul_eq_zero.mp h1).resolve_left hc
      have hb : y₁ t = 0 := (mul_eq_zero.mp h2).resolve_left hc
      exact hreg (by rw [ha, hb]; ring)
    · intro h
      rw [h]
      simp
