import OMAStatements.S_mo_368759_c2
import Mathlib

/-!
Proof of the counterexample for https://mathoverflow.net/questions/368759
Credit: @pankajarm
Question asked by MathCrawler.
PARTIAL answer: the kernel part uses continuity at 0 along the sequence 1/(n+2); the image part
uses that a continuous function on [0,1] is bounded, while 1/sqrt(x) is not.
-/

namespace MO368759C2

open OMA.S_mo_368759_c2 Filter Topology

lemma coord_apply (x : unitInterval) : coord x = ((x : ℝ) : ℂ) := rfl

/-- The points 1/(n+2) of the unit interval. -/
noncomputable def seqPt (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

lemma seqPt_pos (n : ℕ) : (0 : ℝ) < (seqPt n : ℝ) := by
  show (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity

lemma seqPt_tendsto : Tendsto seqPt atTop (𝓝 zeroPt) := by
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0)
  have h : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := h.inv_tendsto_atTop
  refine this.congr (fun n => ?_)
  simp [one_div]

lemma kernel_zero (f : C(unitInterval, ℂ)) (hf : coord * f = 0) : f = 0 := by
  have hpos : ∀ x : unitInterval, (0 : ℝ) < x → f x = 0 := by
    intro x hx
    have h := congrArg (fun F : C(unitInterval, ℂ) => F x) hf
    simp only [ContinuousMap.mul_apply, coord_apply, ContinuousMap.zero_apply] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (Complex.ofReal_eq_zero.mp h) hx.ne'
    · exact h
  ext x
  simp only [ContinuousMap.zero_apply]
  rcases (unitInterval.nonneg x).lt_or_eq with hx | hx
  · exact hpos x hx
  · have hx0 : x = zeroPt := Subtype.ext hx.symm
    subst hx0
    have ht : Tendsto (fun n => f (seqPt n)) atTop (𝓝 (f zeroPt)) :=
      (f.continuous.tendsto _).comp seqPt_tendsto
    have h0 : (fun n => f (seqPt n)) = fun _ => (0 : ℂ) := funext fun n => hpos _ (seqPt_pos n)
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

lemma fiber_kernel (x : unitInterval) :
    (∃ v : ℂ, v ≠ 0 ∧ coord x * v = 0) ↔ (x : ℝ) = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    rw [coord_apply] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Complex.ofReal_eq_zero.mp h
    · exact absurd h hv
  · intro hx
    refine ⟨1, one_ne_zero, ?_⟩
    rw [coord_apply, hx]; simp

/-- The square root of the coordinate. -/
noncomputable def sqrtFun : C(unitInterval, ℂ) :=
  ⟨fun x => ((Real.sqrt (x : ℝ) : ℝ) : ℂ), by fun_prop⟩

lemma sqrt_not_in_image : ¬ ∃ g : C(unitInterval, ℂ), sqrtFun = coord * g := by
  rintro ⟨g, hg⟩
  set M := ‖g‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg g
  -- the point x = 1/(M+1)^2
  have hden : (0 : ℝ) < (M + 1) ^ 2 := by positivity
  have hx1 : 1 / (M + 1) ^ 2 ≤ 1 := by
    rw [div_le_one hden]; nlinarith
  let x : unitInterval := ⟨1 / (M + 1) ^ 2, ⟨by positivity, hx1⟩⟩
  have hxval : (x : ℝ) = 1 / (M + 1) ^ 2 := rfl
  have hsq : Real.sqrt (x : ℝ) = 1 / (M + 1) := by
    rw [hxval, Real.sqrt_div' _ (le_of_lt hden), Real.sqrt_one, Real.sqrt_sq (by linarith)]
  have h := congrArg (fun F : C(unitInterval, ℂ) => F x) hg
  simp only [ContinuousMap.mul_apply, coord_apply] at h
  change ((Real.sqrt (x : ℝ) : ℝ) : ℂ) = ((x : ℝ) : ℂ) * g x at h
  have hn := congrArg norm h
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (unitInterval.nonneg x), hsq, hxval] at hn
  have hgx : ‖g x‖ ≤ M := g.norm_coe_le_norm x
  -- 1/(M+1) = ‖g x‖/(M+1)^2 ≤ M/(M+1)^2 < 1/(M+1)
  have hlt : 1 / (M + 1) ^ 2 * ‖g x‖ < 1 / (M + 1) := by
    have h1 : 1 / (M + 1) ^ 2 * ‖g x‖ ≤ 1 / (M + 1) ^ 2 * M :=
      mul_le_mul_of_nonneg_left hgx (by positivity)
    have h2 : 1 / (M + 1) ^ 2 * M < 1 / (M + 1) := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ hden (by linarith)]
      nlinarith
    linarith
  linarith

end MO368759C2

theorem OMA.solution : type_of% @OMA.S_mo_368759_c2.main := by
  refine ⟨MO368759C2.kernel_zero, MO368759C2.fiber_kernel, ⟨MO368759C2.sqrtFun, ?_,
    MO368759C2.sqrt_not_in_image⟩⟩
  show ((Real.sqrt (0 : ℝ) : ℝ) : ℂ) = 0
  simp
