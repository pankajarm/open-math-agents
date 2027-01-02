import OMAStatements.S_arxiv_1908_01366_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1908_01366_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_01366_c2.main := by
  intro W Q _ _ _ K l p x hx
  obtain ⟨⟨nonneg,hsum,F,hF,off⟩,low,positive⟩ := hx
  let y := project l p x
  have kill (v) (h : l v ≠ p) : y v = 0 := by simp [y, project, cut, h]
  have off' (v) (h : v ∉ F) : y v = 0 := by simp [y, project, cut, off v h]
  have ypos (v) : 0 ≤ y v := by
    apply mul_nonneg _ (inv_nonneg.mpr positive.le)
    unfold cut
    split
    · exact nonneg v
    · exact le_rfl
  have ysum : (∑ v, y v) = 1 := by
    unfold y project
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ positive.ne'
  refine ⟨⟨ypos,ysum,F,hF,off'⟩,kill,?_,?_,?_,?_⟩
  · funext v
    simp [line]
  · funext v
    simp [line]
  · intro t ht hu
    have u : 0 ≤ 1-t := sub_nonneg.mpr hu
    refine ⟨⟨fun v => add_nonneg (mul_nonneg u (nonneg v)) (mul_nonneg ht (ypos v)), ?_, F,hF,?_⟩,?_,?_⟩
    · change (∑ v, line x y t v) = _
      simp only [line, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ysum]
      ring
    · intro v hv
      change line x y t v = 0
      simp [line, off v hv, off' v hv]
    · intro v hv
      have hv' : l v ≠ p := fun h => hv (le_of_eq h)
      change line x y t v = 0
      simp [line, low v hv, kill v hv']
    · have splitMass : ∀ v, cut l p (line x y t) v = (1-t)*cut l p x v + t*y v := by
        intro v
        by_cases h : l v = p
        · simp [cut, h, line]
        · simp [cut, h, kill v h]
      change 0 < ∑ v, cut l p (line x y t) v
      simp only [splitMass, Finset.sum_add_distrib, ← Finset.mul_sum, ysum, mul_one]
      rcases ht.eq_or_lt with h|h
      · rw [← h, sub_zero, one_mul, add_zero]
        exact positive
      · exact add_pos_of_nonneg_of_pos (mul_nonneg u positive.le) h
  · intro pureX t
    have e (v) : cut l p x v = x v := by
      by_cases h : l v = p
      · simp [cut,h]
      · simp [cut,h,pureX v h]
    have hm : mass l p x = 1 := by simp only [mass,e,hsum]
    funext v
    simp only [line, project, hm, e, inv_one, mul_one]
    ring
