import OMAStatements.S_arxiv_2511_14757_c2
import Mathlib

namespace WH04C

open Real Filter Topology OMA.S_arxiv_2511_14757_c2

lemma m_bounds (θ s : ℝ) (hθ : 0 < θ) (hs : s < 1) :
    0 < exp (-(θ * (1 - s))) ∧ exp (-(θ * (1 - s))) < 1 := by
  refine ⟨exp_pos _, ?_⟩
  have : 0 < θ * (1 - s) := mul_pos hθ (by linarith)
  have h := Real.exp_lt_exp.mpr (show -(θ * (1 - s)) < 0 by linarith)
  simpa using h

lemma part1 (θ η s x y : ℝ) (hθ : 0 < θ) (hη : 0 < η) (hs : s < 1) :
    η * deriv (fun z => log (ouDensity θ η s y z)) x =
      2 * θ * exp (-(θ * (1 - s))) * (y - exp (-(θ * (1 - s))) * x) /
        (1 - exp (-(θ * (1 - s))) ^ 2) := by
  obtain ⟨hm0, hm1⟩ := m_bounds θ s hθ hs
  set m := exp (-(θ * (1 - s))) with hm
  have h1m : 0 < 1 - m ^ 2 := by nlinarith
  set v := η * (1 - m ^ 2) / (2 * θ) with hvdef
  have hv : 0 < v := by positivity
  set C := (2 * π * v) ^ (-(1 : ℝ) / 2) with hCdef
  have hC : 0 < C := rpow_pos_of_pos (by positivity) _
  have hfun : (fun z => log (ouDensity θ η s y z)) =
      fun z => log C + (-(y - m * z) ^ 2 / (2 * v)) := by
    funext z
    unfold ouDensity
    simp only
    rw [← hm, ← hvdef, ← hCdef, log_mul hC.ne' (exp_pos _).ne', log_exp]
  have h1 : HasDerivAt (fun z => y - m * z) (0 - m * 1) x :=
    (hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul m)
  have h3 := ((h1.pow 2).neg.div_const (2 * v)).const_add (log C)
  have h3' : HasDerivAt (fun z => log C + (-(y - m * z) ^ 2 / (2 * v))) _ x := h3
  have hd := h3'.deriv
  rw [hfun, hd, hvdef]
  field_simp
  ring

lemma part3 (s : ℝ) (hs : s < 1) :
    Tendsto (fun θ' : ℝ => 2 * θ' * exp (-(θ' * (1 - s))) / (1 - exp (-(θ' * (1 - s))) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (1 - s))) := by
  have hτ : 0 < 1 - s := by linarith
  -- slope of h(t) = -exp(-(2 t (1 - s))) at 0
  have hh : HasDerivAt (fun t : ℝ => -exp (-(2 * t * (1 - s)))) (2 * (1 - s)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -(2 * t * (1 - s))) (-(2 * 1 * (1 - s))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (1 - s)).neg
    refine (h1.exp.neg).congr_deriv ?_
    norm_num
  have hsl := hh.tendsto_slope_zero_right
  have hnum : Tendsto (fun t : ℝ => 2 * exp (-(t * (1 - s)))) (𝓝[>] 0) (𝓝 (2 * exp (-(0 * (1 - s))))) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    exact ((continuous_const.mul ((continuous_id.mul continuous_const).neg.rexp)).tendsto 0)
  have hlim := hnum.div hsl (by positivity)
  have hval : 2 * exp (-(0 * (1 - s))) / (2 * (1 - s)) = 1 / (1 - s) := by
    simp; field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (t : ℝ) ≠ 0 := (ne_of_lt ht).symm
  have hsq : exp (-(t * (1 - s))) ^ 2 = exp (-(2 * t * (1 - s))) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [Pi.div_apply, smul_eq_mul, zero_add, hsq]
  have he : exp (-(2 * 0 * (1 - s))) = 1 := by simp
  rw [he]
  field_simp
  ring

end WH04C

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757_c2.main := by
  intro θ η s x y hθ hη hs
  obtain ⟨hm0, hm1⟩ := WH04C.m_bounds θ s hθ hs
  refine ⟨WH04C.part1 θ η s x y hθ hη hs, ?_, WH04C.part3 s hs⟩
  set m := Real.exp (-(θ * (1 - s)))
  have h1m : 0 < 1 - m ^ 2 := by nlinarith
  have key : 2 * θ / (1 - m ^ 2) * (y - m * x) - 2 * θ * m * (y - m * x) / (1 - m ^ 2)
      = 2 * θ * (1 - m) / (1 - m ^ 2) * (y - m * x) := by
    field_simp
  have hc : 2 * θ * (1 - m) / (1 - m ^ 2) ≠ 0 := by
    have : 0 < 1 - m := by linarith
    positivity
  constructor
  · intro hne heq
    apply hne
    rw [heq, sub_self]
    simp
  · intro hne heq
    have : 2 * θ * (1 - m) / (1 - m ^ 2) * (y - m * x) = 0 := by rw [← key, heq]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact hc h
    · exact hne (by linarith)
