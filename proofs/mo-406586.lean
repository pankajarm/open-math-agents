import OMAStatements.S_mo_406586
import Mathlib
-- Credit: @pankajarm

open Filter Topology

namespace OMA.X199w3C

open OMA.S_mo_406586

theorem part1 (p : ℕ) (a : ℝ) (U LU : ℝ → ℝ) (lam₀ v Lv : ℝ)
    (hL : ∀ lam : ℝ, LU lam = a * (U lam) ^ p) (hU : HasDerivAt U v lam₀)
    (hLU : HasDerivAt LU Lv lam₀) : Lv = (p : ℝ) * a * (U lam₀) ^ (p - 1) * v := by
  have hf : LU = fun lam => a * (U lam) ^ p := funext hL
  have h2 : HasDerivAt LU (a * ((p : ℝ) * (U lam₀) ^ (p - 1) * v)) lam₀ := by
    rw [hf]
    exact (hU.pow p).const_mul a
  rw [hLU.unique h2]
  ring

theorem wconst (a q v₁ v₂ : ℝ → ℝ)
    (h1 : Differentiable ℝ v₁) (h2 : Differentiable ℝ v₂)
    (h3 : Differentiable ℝ (fun x => a x * deriv v₁ x))
    (h4 : Differentiable ℝ (fun x => a x * deriv v₂ x))
    (e1 : ∀ x : ℝ, -deriv (fun t => a t * deriv v₁ t) x = q x * v₁ x)
    (e2 : ∀ x : ℝ, -deriv (fun t => a t * deriv v₂ t) x = q x * v₂ x) :
    ∀ x y : ℝ, weightedWronskian a v₁ v₂ x = weightedWronskian a v₁ v₂ y := by
  have hW : ∀ x, HasDerivAt (weightedWronskian a v₁ v₂) 0 x := by
    intro x
    have d1 := (h1 x).hasDerivAt
    have d2 := (h2 x).hasDerivAt
    have d3 := (h3 x).hasDerivAt
    have d4 := (h4 x).hasDerivAt
    have := (d1.mul d4).sub (d3.mul d2)
    have hz : deriv v₁ x * (a x * deriv v₂ x) + v₁ x * deriv (fun t => a t * deriv v₂ t) x -
        (deriv (fun t => a t * deriv v₁ t) x * v₂ x + (a x * deriv v₁ x) * deriv v₂ x) = 0 := by
      have k1 := e1 x
      have k2 := e2 x
      have k1' : deriv (fun t => a t * deriv v₁ t) x = -(q x * v₁ x) := by linarith
      have k2' : deriv (fun t => a t * deriv v₂ t) x = -(q x * v₂ x) := by linarith
      rw [k1', k2']
      ring
    rw [hz] at this
    exact this
  intro x y
  exact is_const_of_deriv_eq_zero (fun z => (hW z).differentiableAt)
    (fun z => (hW z).deriv) x y

end OMA.X199w3C

theorem OMA.solution : type_of% @OMA.S_mo_406586.main := by
  refine ⟨OMA.X199w3C.part1, ?_⟩
  intro a q v₁ v₂ h1 h2 h3 h4 e1 e2
  have hc := OMA.X199w3C.wconst a q v₁ v₂ h1 h2 h3 h4 e1 e2
  refine ⟨hc, ?_⟩
  intro ht ha hv
  have hW0 : ∀ x, OMA.S_mo_406586.weightedWronskian a v₁ v₂ x = 0 := by
    intro x
    have hfun : OMA.S_mo_406586.weightedWronskian a v₁ v₂ =
        fun _ => OMA.S_mo_406586.weightedWronskian a v₁ v₂ x := funext fun y => hc y x
    rw [hfun] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hg : ∀ x, HasDerivAt (fun y => v₂ y / v₁ y) 0 x := by
    intro x
    have d := ((h2 x).hasDerivAt).div ((h1 x).hasDerivAt) (hv x)
    have hz : deriv v₂ x * v₁ x - v₂ x * deriv v₁ x = 0 := by
      have k := hW0 x
      unfold OMA.S_mo_406586.weightedWronskian at k
      have : a x * (deriv v₂ x * v₁ x - v₂ x * deriv v₁ x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (ha x)
      · exact h
    rw [hz, zero_div] at d
    exact d
  refine ⟨v₂ 0 / v₁ 0, fun x => ?_⟩
  have := is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv) x 0
  rw [← this]
  field_simp [hv x]
