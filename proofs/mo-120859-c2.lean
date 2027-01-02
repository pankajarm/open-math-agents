import OMAStatements.S_mo_120859_c2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_120859_c2 Filter Topology

private lemma shrinking (f : C(ℂ, ℝ)) (hf : ∀ z, |f z| ≤ ‖z‖) (d : ℝ) :
    Tendsto (fun k : ℕ => mode f ((k+1)^2) (d / ((k+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
  have hd : Tendsto (fun k : ℕ => d / ((k+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat d).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (a := fun k : ℕ => ‖d / ((k+1 : ℕ) : ℝ)‖) ?_ (by simpa using hd.norm)
  intro k
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  change ‖d / ((k+1 : ℕ) : ℝ) * f ((z : ℂ)^((k+1)^2))‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (f _)]
  have h := hf ((z : ℂ)^((k+1)^2))
  rw [norm_pow, Circle.norm_coe, one_pow] at h
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem OMA.solution : type_of% @OMA.S_mo_120859_c2.main := by
  intro G E _ _ _ _ _ _ _ T p ι c hT hι hc hcomm
  rintro ⟨s, hs, hsec⟩
  let x := fun k : ℕ => T.comp (mode cosine ((k+1)^2) (1 / ((k+1 : ℕ) : ℝ)))
  let y := fun k : ℕ => T.comp (mode sine ((k+1)^2) ((Real.pi / c) / ((k+1 : ℕ) : ℝ)))
  have ht : Tendsto (fun f : C(Circle, ℝ) => T.comp f) (𝓝 0) (𝓝 1) := by
    have hz : T.comp (0 : C(Circle, ℝ)) = 1 := ContinuousMap.ext fun _ => hT
    rw [← hz]
    exact T.continuous_postcomp.continuousAt
  have hx : Tendsto x atTop (𝓝 1) := ht.comp (shrinking cosine Complex.abs_re_le_norm 1)
  have hy : Tendsto y atTop (𝓝 1) := ht.comp (shrinking sine Complex.abs_im_le_norm (Real.pi / c))
  have h₁ := hs.tendsto.comp hx
  have h₂ := hs.tendsto.comp hy
  have hlim : Tendsto (fun k => s (x k) * s (y k) * (s (x k))⁻¹ * (s (y k))⁻¹)
      atTop (𝓝 1) := by
    simpa only [mul_inv_cancel_right, mul_inv_cancel, Function.comp_apply] using
      (((h₁.mul h₂).mul h₁.inv).mul h₂.inv)
  have he : (1 : E) = ι (Circle.exp Real.pi) := by
    apply tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds
    filter_upwards [hx.eventually hsec, hy.eventually hsec] with k hk hl
    have h := hcomm ((k+1)^2) _ _ _ _ hk hl
    have hp : c * (((k+1)^2 : ℕ) : ℝ) * (1 / ((k+1 : ℕ) : ℝ)) *
        ((Real.pi / c) / ((k+1 : ℕ) : ℝ)) = Real.pi := by
      rw [Nat.cast_pow]
      field_simp
    rw [hp] at h
    exact h
  exact Circle.exp_pi_ne_one (hι (he.symm.trans (map_one ι).symm))
