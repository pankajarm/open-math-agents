import OMAStatements.S_mo_5126
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.x202_alg {R : Type*} [CommRing R]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (A R_A : V →ₗ[R] V) (B R_B : W →ₗ[R] W) (w : R)
    (hA : (A - w • LinearMap.id) ∘ₗ R_A = LinearMap.id)
    (hB : (B + w • LinearMap.id) ∘ₗ R_B = LinearMap.id) :
    (TensorProduct.map A LinearMap.id + TensorProduct.map LinearMap.id B) ∘ₗ
        TensorProduct.map R_A R_B =
      TensorProduct.map LinearMap.id R_B + TensorProduct.map R_A LinearMap.id := by
  have hA' : A ∘ₗ R_A = LinearMap.id + w • R_A := by
    rw [LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.id_comp] at hA
    rw [← hA]; abel
  have hB' : B ∘ₗ R_B = LinearMap.id + (-w) • R_B := by
    rw [LinearMap.add_comp, LinearMap.smul_comp, LinearMap.id_comp] at hB
    rw [← hB, neg_smul]; abel
  rw [LinearMap.add_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp, hA', hB',
    LinearMap.id_comp, LinearMap.id_comp, TensorProduct.map_add_left, TensorProduct.map_add_right,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right]
  module

theorem OMA.x202_cx (a b c : ℂ) (R : ℝ) (h1 : ‖a - c‖ < R) (h2 : R < ‖-b - c‖) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(c, R), (w - a)⁻¹ * (w + b)⁻¹) = (a + b)⁻¹ := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z + b)⁻¹) (Metric.closedBall c R) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv (by fun_prop)
    intro h0
    have : z = -b := by linear_combination h0
    rw [Metric.mem_closedBall, dist_eq_norm, this] at hz
    linarith
  have hw : a ∈ Metric.ball c R := by rwa [Metric.mem_ball, dist_eq_norm]
  have := hd.circleIntegral_sub_inv_smul hw
  simp only [smul_eq_mul] at this
  rw [this, ← mul_assoc, inv_mul_cancel₀, one_mul]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem OMA.solution : type_of% @OMA.S_mo_5126.main :=
  ⟨fun A R_A B R_B w hA hB => OMA.x202_alg A R_A B R_B w hA hB, OMA.x202_cx⟩
