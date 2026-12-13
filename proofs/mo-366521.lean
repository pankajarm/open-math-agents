import OMAStatements.S_mo_366521
import Mathlib
-- Credit: @pankajarm

theorem OMA.sol_aux_366521_ball {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Set E) (x : E) (hx : x ∈ M) (e : E) (he : ‖e‖ < 1) :
    x + Metric.infDist x Mᶜ • e ∈ M := by
  by_contra hp
  have h1 : Metric.infDist x Mᶜ ≤ dist x (x + Metric.infDist x Mᶜ • e) :=
    Metric.infDist_le_dist_of_mem hp
  have h0 : 0 ≤ Metric.infDist x Mᶜ := Metric.infDist_nonneg
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg h0] at h1
  have hz : Metric.infDist x Mᶜ = 0 := by nlinarith [norm_nonneg e]
  rw [hz, zero_smul, add_zero] at hp
  exact hp hx

theorem OMA.solution : type_of% @OMA.S_mo_366521.main := by
  intro E _ _ M hM hne
  refine ⟨hM, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set dx := Metric.infDist x Mᶜ with hdx
  set dy := Metric.infDist y Mᶜ with hdy
  have hdx0 : 0 ≤ dx := Metric.infDist_nonneg
  have hdy0 : 0 ≤ dy := Metric.infDist_nonneg
  set r := a * dx + b * dy with hr
  rw [Metric.le_infDist hne]
  intro w hw
  by_contra hlt
  push Not at hlt
  have hr0 : 0 < r := lt_of_le_of_lt dist_nonneg hlt
  set e : E := (1 / r) • (w - (a • x + b • y)) with he
  have hen : ‖e‖ < 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm,
      dist_comm]
    rw [one_div, inv_mul_lt_one₀ hr0]
    exact hlt
  have hpx := OMA.sol_aux_366521_ball M x hx e hen
  have hpy := OMA.sol_aux_366521_ball M y hy e hen
  have hconv := hM hpx hpy ha hb hab
  have hw' : a • (x + dx • e) + b • (y + dy • e) = w := by
    have : a • (x + dx • e) + b • (y + dy • e) = (a • x + b • y) + r • e := by
      clear_value e
      rw [hr]
      simp only [smul_add, add_smul, smul_smul]
      abel
    rw [this, he, smul_smul, mul_one_div_cancel hr0.ne', one_smul]
    abel
  rw [hw'] at hconv
  exact hw hconv
