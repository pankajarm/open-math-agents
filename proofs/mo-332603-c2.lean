import OMAStatements.S_mo_332603_c2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

open Filter Complex
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_332603_c2.main := by
  rintro G _ ⟨S, ε, hε, hK⟩
  have realCase (f : G → ℝ) (hf : ∀ g h, f (g * h) = f g + f h) : f = 0 := by
    let χ (t : ℝ) (g : G) := Complex.exp (↑(t * f g) * I)
    have hmul (t : ℝ) (g h : G) : χ t (g * h) = χ t g * χ t h := by
      simp only [χ, hf, mul_add, ofReal_add, add_mul, Complex.exp_add]
    have unit (t : ℝ) (g : G) : ‖χ t g‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have hd (g : G) : HasDerivAt (fun t => χ t g) (↑(f g) * I) 0 := by
      simpa [χ] using (((hasDerivAt_id' (0 : ℝ)).mul_const (f g)).ofReal_comp.mul_const I).cexp
    have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ S, ‖χ t s - 1‖ < ε := by
      rw [Filter.eventually_all_finset]
      intro s _
      exact ((hd s).continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (by simpa [χ] using hε : ‖χ 0 s - 1‖ < ε))
    funext g
    have heq : (fun t => χ t g) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℂ) := by
      filter_upwards [hsmall] with t ht
      obtain ⟨z, hz, hfix⟩ := hK (χ t) (hmul t) (unit t) ht
      exact mul_right_cancel₀ hz ((hfix g).trans (one_mul z).symm)
    have hzero := (hd g).unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq heq)
    have hcast : (f g : ℂ) = 0 := (mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero
    exact Complex.ofReal_eq_zero.mp hcast
  refine ⟨realCase, ?_⟩
  intro f hf
  have hr := realCase (fun g => (f g : ℝ)) (fun g h => by rw [hf, Rat.cast_add])
  funext g
  have h : (f g : ℝ) = 0 := congrFun hr g
  exact Rat.cast_eq_zero.mp h
