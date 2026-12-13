import OMAStatements.S_mo_178077
import Mathlib
-- Credit: @pankajarm

namespace OMA.P178077

open OMA.S_mo_178077

noncomputable def sq1 (p : ℝ × ℝ) : ℝ := Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)

theorem sq1_pos (p : ℝ × ℝ) : 0 < sq1 p := by
  unfold sq1; apply Real.sqrt_pos.mpr; positivity

theorem sq1_sq (p : ℝ × ℝ) : sq1 p ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2 := by
  unfold sq1; rw [Real.sq_sqrt]; positivity

theorem sq1_cont : Continuous sq1 := by
  unfold sq1; fun_prop

noncomputable def fwd (p : ℝ × ℝ) : UpperHemisphere :=
  ⟨(p.1 / sq1 p, p.2 / sq1 p, 1 / sq1 p), by
    have h := sq1_pos p
    have h2 := sq1_sq p
    refine ⟨?_, by positivity⟩
    simp only
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, h2]
    field_simp
    ring⟩

noncomputable def bwd (q : UpperHemisphere) : ℝ × ℝ := (q.1.1 / q.1.2.2, q.1.2.1 / q.1.2.2)

theorem sq1_bwd (q : UpperHemisphere) : sq1 (bwd q) = 1 / q.1.2.2 := by
  obtain ⟨⟨a, b, c⟩, h1, h2⟩ := q
  simp only at h1 h2
  unfold sq1 bwd
  simp only
  have : 1 + (a / c) ^ 2 + (b / c) ^ 2 = (1 / c) ^ 2 := by
    field_simp
    linarith
  rw [this, Real.sqrt_sq (by positivity)]

noncomputable def phi : (ℝ × ℝ) ≃ₜ UpperHemisphere where
  toFun := fwd
  invFun := bwd
  left_inv p := by
    have h := (sq1_pos p).ne'
    unfold fwd bwd
    simp only
    ext <;> simp only <;> field_simp
  right_inv q := by
    have e := sq1_bwd q
    obtain ⟨⟨a, b, c⟩, h1, h2⟩ := q
    simp only at h1 h2 e
    apply Subtype.ext
    simp only [fwd, e]
    unfold bwd
    simp only
    ext <;> simp only <;> field_simp
  continuous_toFun := by
    unfold fwd
    have hc := sq1_cont
    have hne : ∀ p, sq1 p ≠ 0 := fun p => (sq1_pos p).ne'
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact Continuous.div continuous_fst hc hne
    · exact Continuous.div continuous_snd hc hne
    · exact Continuous.div continuous_const hc hne
  continuous_invFun := by
    unfold bwd
    have hne : ∀ q : UpperHemisphere, q.1.2.2 ≠ 0 := fun q => q.2.2.ne'
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.div (by fun_prop) (by fun_prop) hne
    · exact Continuous.div (by fun_prop) (by fun_prop) hne

end OMA.P178077

theorem OMA.solution : type_of% @OMA.S_mo_178077.main :=
  ⟨OMA.P178077.phi, fun _ => rfl, fun _ => rfl⟩
