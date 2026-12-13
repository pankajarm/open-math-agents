import OMAStatements.S_mo_313080
import Mathlib
-- Credit: @pankajarm
namespace OMA.X213w7_313080
open OMA.S_mo_313080 MeasureTheory

theorem flux_deriv (U f : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (fun y => deriv f y * Real.exp (-U y)) (langevinGen U f x * Real.exp (-U x)) x := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hd1 : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf1.differentiable (by norm_num)) x).hasDerivAt
  have hU1 : HasDerivAt U (deriv U x) x := ((hU.differentiable (by norm_num)) x).hasDerivAt
  have hw : HasDerivAt (fun y => Real.exp (-U y)) (Real.exp (-U x) * (-deriv U x)) x :=
    (hU1.neg).exp
  refine (hd1.mul hw).congr_deriv ?_
  unfold langevinGen
  ring

theorem cont_gen (U f : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) :
    Continuous (langevinGen U f) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have h1 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have h2 : Continuous (deriv U) := hU.continuous_deriv le_rfl
  have h3 : Continuous (deriv f) := hf1.continuous
  exact h1.sub (h2.mul h3)

theorem cs_gen (U f : ℝ → ℝ) (hcf : HasCompactSupport f) :
    HasCompactSupport (langevinGen U f) := by
  have h2 : HasCompactSupport (fun x => deriv U x * deriv f x) := hcf.deriv.mul_left
  exact hcf.deriv.deriv.sub h2

theorem cont_w (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U) : Continuous (fun y => Real.exp (-U y)) :=
  (hU.continuous.neg).rexp

theorem ibp (U f g : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (_hcf : HasCompactSupport f) (hcg : HasCompactSupport g) :
    ∫ x, langevinGen U f x * g x * Real.exp (-U x) =
        -(∫ x, deriv f x * deriv g x * Real.exp (-U x)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
  have hg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.1 hg).2.2
  have hw := cont_w U hU
  have hL := cont_gen U f hU hf
  have hgc : Continuous g := hg.continuous
  have hdg : Continuous (deriv g) := hg1.continuous
  have hdf : Continuous (deriv f) := hf1.continuous
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (u' := deriv g)
    (v := fun y => deriv f y * Real.exp (-U y))
    (v' := fun y => langevinGen U f y * Real.exp (-U y))
    (fun x _ => ((hg.differentiable (by norm_num)) x).hasDerivAt)
    (fun x _ => flux_deriv U f hU hf x)
    ((hgc.mul (hL.mul hw)).integrable_of_hasCompactSupport (hcg.mul_right))
    ((hdg.mul (hdf.mul hw)).integrable_of_hasCompactSupport (hcg.deriv.mul_right))
    ((hgc.mul (hdf.mul hw)).integrable_of_hasCompactSupport (hcg.mul_right))
  have e1 : (∫ x, langevinGen U f x * g x * Real.exp (-U x)) =
      ∫ x, g x * (langevinGen U f x * Real.exp (-U x)) := by
    congr 1; funext x; ring
  have e2 : (∫ x, deriv f x * deriv g x * Real.exp (-U x)) =
      ∫ x, deriv g x * (deriv f x * Real.exp (-U x)) := by
    congr 1; funext x; ring
  rw [e1, e2]
  exact key

theorem solution' : ∀ (U f g : ℝ → ℝ),
      ContDiff ℝ 1 U →
      ContDiff ℝ 2 f → ContDiff ℝ 2 g →
      HasCompactSupport f → HasCompactSupport g →
      (∫ x, langevinGen U f x * g x * Real.exp (-U x) =
        -(∫ x, deriv f x * deriv g x * Real.exp (-U x))) ∧
      (∫ x, langevinGen U f x * g x * Real.exp (-U x) =
        ∫ x, f x * langevinGen U g x * Real.exp (-U x)) ∧
      (∫ x, langevinGen U f x * Real.exp (-U x) = 0) := by
  intro U f g hU hf hg hcf hcg
  refine ⟨ibp U f g hU hf hg hcf hcg, ?_, ?_⟩
  · rw [ibp U f g hU hf hg hcf hcg]
    have h2 := ibp U g f hU hg hf hcg hcf
    have e1 : (∫ x, f x * langevinGen U g x * Real.exp (-U x)) =
        ∫ x, langevinGen U g x * f x * Real.exp (-U x) := by
      congr 1; funext x; ring
    have e2 : (∫ x, deriv f x * deriv g x * Real.exp (-U x)) =
        ∫ x, deriv g x * deriv f x * Real.exp (-U x) := by
      congr 1; funext x; ring
    rw [e1, h2, e2]
  · have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 hf).2.2
    have hw := cont_w U hU
    have hL := cont_gen U f hU hf
    exact integral_eq_zero_of_hasDerivAt_of_integrable (flux_deriv U f hU hf)
      ((hL.mul hw).integrable_of_hasCompactSupport ((cs_gen U f hcf).mul_right))
      ((hf1.continuous.mul hw).integrable_of_hasCompactSupport (hcf.deriv.mul_right))

end OMA.X213w7_313080

theorem OMA.solution : type_of% @OMA.S_mo_313080.main := OMA.X213w7_313080.solution'
