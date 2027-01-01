import OMAStatements.S_arxiv_2303_14563_c2
import Mathlib

open OMA.S_arxiv_2303_14563_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14563_c2.main := by
  intro N α hN hα
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hαne : α ≠ 0 := ne_of_gt hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have hd := Real.hasDerivAt_rpow_const (x := r) (p := 2 - (N : ℝ)) (Or.inl (ne_of_gt hr))
    have := (hd.const_sub (((N : ℝ) - 2 + α) / α))
    have e : (2 - (N : ℝ) - 1) = 1 - (N : ℝ) := by ring
    rw [e] at this
    unfold h h1
    refine this.congr_deriv ?_
    ring
  · intro r hr
    have hd := Real.hasDerivAt_rpow_const (x := r) (p := 1 - (N : ℝ)) (Or.inl (ne_of_gt hr))
    have := hd.const_mul ((N : ℝ) - 2)
    have e : (1 - (N : ℝ) - 1) = -(N : ℝ) := by ring
    rw [e] at this
    unfold h1 h2
    refine this.congr_deriv ?_
    ring
  · intro r hr
    unfold h1 h2
    have hsplit : r ^ (1 - (N : ℝ)) = r * r ^ (-(N : ℝ)) := by
      rw [show (1 - (N : ℝ)) = 1 + (-(N : ℝ)) by ring, Real.rpow_add hr, Real.rpow_one]
    rw [hsplit]
    field_simp
    ring
  · unfold h
    rw [Real.one_rpow]
    field_simp
    ring
  · unfold h h1
    rw [Real.one_rpow, Real.one_rpow]
    field_simp
    ring
  · intro a ha b hb hab
    have ha1 : (1 : ℝ) ≤ a := ha
    have hlt : b ^ (2 - (N : ℝ)) < a ^ (2 - (N : ℝ)) :=
      Real.rpow_lt_rpow_of_neg (by linarith) hab (by linarith)
    unfold h
    linarith
  · intro r hr
    have hpos : 0 < r ^ (2 - (N : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hle : r ^ (2 - (N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
    have e : ((N : ℝ) - 2 + α) / α = ((N : ℝ) - 2) / α + 1 := by field_simp
    unfold h
    constructor <;> linarith
