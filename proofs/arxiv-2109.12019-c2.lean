import OMAStatements.S_arxiv_2109_12019_c2
import Mathlib

namespace W01Y

lemma dens_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ x * Real.log (x / y) - x + y := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [inv_div] at h
  have : x * (1 - y / x) ≤ x * Real.log (x / y) := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at this
  linarith

lemma dens_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x - (Real.exp 1 - 1) * y ≤ x * Real.log (x / y) - x + y := by
  have he := Real.exp_pos 1
  have hz : 0 < x / (Real.exp 1 * y) := div_pos hx (mul_pos he hy)
  have h := Real.one_sub_inv_le_log_of_pos hz
  rw [inv_div, Real.log_div hx.ne' (mul_pos he hy).ne', Real.log_mul he.ne' hy.ne',
    Real.log_exp] at h
  rw [Real.log_div hx.ne' hy.ne']
  have : x * (1 - Real.exp 1 * y / x) ≤ x * (Real.log x - (1 + Real.log y)) :=
    mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hx.ne'] at this
  nlinarith

end W01Y

open OMA.S_arxiv_2109_12019_c2 W01Y in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_12019_c2.main := by
  intro I _ f uInf u T hInf hent hpos hder
  set g : ℝ → ℝ := fun t => entropy uInf (u t) with hg
  have hgd : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (∑ i, f (u t) i * Real.log (u t i / uInf i)) t := by
    intro t ht
    have hsum : HasDerivAt (fun s => ∑ i, (u s i * Real.log (u s i / uInf i) - u s i + uInf i))
        (∑ i, f (u t) i * Real.log (u t i / uInf i)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h1 := hder t ht i
      have hp := hpos t ht i
      have h2 : HasDerivAt (fun s => u s i / uInf i) (f (u t) i / uInf i) t := h1.div_const _
      have h3 : HasDerivAt (fun s => Real.log (u s i / uInf i))
          (f (u t) i / uInf i / (u t i / uInf i)) t :=
        h2.log (div_pos hp (hInf i)).ne'
      have h4 := ((h1.mul h3).sub h1).add_const (uInf i)
      refine h4.congr_deriv ?_
      have hy := (hInf i).ne'
      field_simp
      ring
    exact hsum
  have hcont : ContinuousOn g (Set.Icc 0 T) := fun t ht =>
    (hgd t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont
    · intro t ht
      exact (hgd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hent _ (hpos t (interior_subset ht))
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hdec : g t ≤ g 0 := hanti h0 ht ht.1
  refine ⟨hdec, ?_⟩
  intro i
  have hlow := dens_lower (u t i) (uInf i) (hpos t ht i) (hInf i)
  have hsing : u t i * Real.log (u t i / uInf i) - u t i + uInf i ≤ entropy uInf (u t) := by
    unfold entropy
    exact Finset.single_le_sum (f := fun j => u t j * Real.log (u t j / uInf j) - u t j + uInf j)
      (fun j _ => dens_nonneg _ _ (hpos t ht j) (hInf j)) (Finset.mem_univ i)
  have hInfle : uInf i ≤ ∑ j, uInf j :=
    Finset.single_le_sum (fun j _ => (hInf j).le) (Finset.mem_univ i)
  have he : 0 ≤ Real.exp 1 - 1 := by
    have := Real.add_one_le_exp 1; linarith
  have : (Real.exp 1 - 1) * uInf i ≤ (Real.exp 1 - 1) * ∑ j, uInf j :=
    mul_le_mul_of_nonneg_left hInfle he
  have hg0 : g t = entropy uInf (u t) := rfl
  have hg1 : g 0 = entropy uInf (u 0) := rfl
  linarith
