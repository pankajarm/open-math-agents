import OMAStatements.S_mo_227091
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_227091

lemma ds_x214 (A B : ℝ → ℝ) (t x : ℝ) (hA : DifferentiableAt ℝ A t)
    (hB : DifferentiableAt ℝ B t) :
    deriv (fun s => cirAnsatz A B s x) t = cirAnsatz A B t x * (-deriv A t - deriv B t * x) := by
  have h := ((hA.hasDerivAt.neg).sub (hB.hasDerivAt.mul_const x)).exp
  exact h.deriv

lemma dy_x214 (A B : ℝ → ℝ) (t y : ℝ) :
    HasDerivAt (fun y => cirAnsatz A B t y) (cirAnsatz A B t y * (-B t)) y := by
  have h : HasDerivAt (fun y => cirAnsatz A B t y) (Real.exp (-A t - B t * y) * -(B t * 1)) y :=
    (((hasDerivAt_id y).const_mul (B t)).const_sub (-A t)).exp
  refine h.congr_deriv ?_
  rw [mul_one]
  rfl

lemma dy_fun_x214 (A B : ℝ → ℝ) (t : ℝ) :
    deriv (fun y => cirAnsatz A B t y) = fun y => cirAnsatz A B t y * (-B t) := by
  funext y
  exact (dy_x214 A B t y).deriv

lemma dyy_x214 (A B : ℝ → ℝ) (t x : ℝ) :
    deriv (deriv (fun y => cirAnsatz A B t y)) x = cirAnsatz A B t x * (-B t) * (-B t) := by
  rw [dy_fun_x214]
  exact ((dy_x214 A B t x).mul_const (-B t)).deriv

lemma part1_x214 : ∀ (A B : ℝ → ℝ) (κ θ σ μ t : ℝ),
      DifferentiableAt ℝ A t →
      DifferentiableAt ℝ B t →
      ((∀ x : ℝ,
        deriv (fun s => cirAnsatz A B s x) t =
          κ * (θ - x) * deriv (fun y => cirAnsatz A B t y) x +
            (1 / 2 : ℝ) * σ ^ 2 * x * deriv (deriv (fun y => cirAnsatz A B t y)) x -
            μ * x * cirAnsatz A B t x) ↔
      (deriv A t = κ * θ * B t ∧
        deriv B t = -κ * B t - (1 / 2 : ℝ) * σ ^ 2 * (B t) ^ 2 + μ)) := by
  intro A B κ θ σ μ t hA hB
  simp only [ds_x214 A B _ _ hA hB, dyy_x214, (dy_x214 A B t _).deriv]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have p0 : 0 < cirAnsatz A B t 0 := Real.exp_pos _
    have p1 : 0 < cirAnsatz A B t 1 := Real.exp_pos _
    have e0 : (-deriv A t - deriv B t * 0) = κ * (θ - 0) * (-B t) +
        (1 / 2 : ℝ) * σ ^ 2 * 0 * ((-B t) * (-B t)) - μ * 0 := by
      apply mul_left_cancel₀ p0.ne'
      linear_combination h0
    have e1 : (-deriv A t - deriv B t * 1) = κ * (θ - 1) * (-B t) +
        (1 / 2 : ℝ) * σ ^ 2 * 1 * ((-B t) * (-B t)) - μ * 1 := by
      apply mul_left_cancel₀ p1.ne'
      linear_combination h1
    constructor
    · linear_combination -e0
    · linear_combination e0 - e1
  · rintro ⟨h1, h2⟩ x
    rw [h1, h2]
    ring

lemma part2_x214 : ∀ (κ σ μ : ℝ),
      0 < κ ^ 2 + 2 * σ ^ 2 * μ →
      0 ≤ σ ^ 2 * μ →
      cirB κ σ μ 0 = 0 ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (cirB κ σ μ)
          (-κ * cirB κ σ μ t - (1 / 2 : ℝ) * σ ^ 2 * (cirB κ σ μ t) ^ 2 + μ) t := by
  intro κ σ μ hpos hnn
  set γ := Real.sqrt (κ ^ 2 + 2 * σ ^ 2 * μ) with hγdef
  have hγ2 : γ ^ 2 = κ ^ 2 + 2 * σ ^ 2 * μ := Real.sq_sqrt hpos.le
  have hγpos : 0 < γ := Real.sqrt_pos.mpr hpos
  have hγk : 0 ≤ γ + κ := by nlinarith [sq_nonneg (γ + κ), sq_nonneg (γ - κ)]
  have hfun : cirB κ σ μ = fun t => 2 * μ * (Real.exp (γ * t) - 1) /
      ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) := rfl
  refine ⟨by simp [hfun], ?_⟩
  intro t ht
  have he1 : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (mul_nonneg hγpos.le ht)
  have hD : 0 < (γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ := by
    nlinarith [mul_nonneg hγk (sub_nonneg.mpr he1)]
  have he : HasDerivAt (fun t => Real.exp (γ * t)) (Real.exp (γ * t) * (γ * 1)) t :=
    ((hasDerivAt_id t).const_mul γ).exp
  have hN := (he.sub_const 1).const_mul (2 * μ)
  have hDd := ((he.sub_const 1).const_mul (γ + κ)).add_const (2 * γ)
  have hq := hN.div hDd hD.ne'
  have hq' : HasDerivAt (cirB κ σ μ) ((2 * μ * (Real.exp (γ * t) * (γ * 1)) *
      ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) -
        2 * μ * (Real.exp (γ * t) - 1) * ((γ + κ) * (Real.exp (γ * t) * (γ * 1)))) /
      ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) ^ 2) t := hq
  refine hq'.congr_deriv ?_
  rw [show cirB κ σ μ t = 2 * μ * (Real.exp (γ * t) - 1) /
      ((γ + κ) * (Real.exp (γ * t) - 1) + 2 * γ) from rfl]
  field_simp
  linear_combination (-μ * (Real.exp (γ * t) - 1) ^ 2) * hγ2

theorem OMA.solution : type_of% @OMA.S_mo_227091.main := ⟨part1_x214, part2_x214⟩
