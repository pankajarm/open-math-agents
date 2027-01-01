import OMAStatements.S_arxiv_2512_24346_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2512_24346_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346_c2.main := by
  intro k j hj hjk
  have hk : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have diff (u : ℝ) :
      peak k j - (x k j u - ((j+u)/k)^2) = ((k-j-(k+1)*u)/(k*(k+1)))^2 := by
    unfold peak x
    field_simp
    ring
  have gap : 1 / (4*k) - peak k j = (k-2*j-1)^2/(4*k*(k+1)^2) := by
    unfold peak
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · apply sub_nonneg.mp
    rw [gap]
    positivity
  · intro mid
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [gap,mid]
    ring
  · intro u hu hu1 t e
    have ht : 0 ≤ t := div_nonneg (by linarith) hk.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hk).mpr (by linarith)
    have pos : e = (t*(1-t) + u*(1-u)/k)/(k+1) := by
      unfold e t x
      field_simp
      ring
    have he : 0 ≤ e := by
      rw [pos]
      exact div_nonneg (add_nonneg (mul_nonneg ht (sub_nonneg.mpr ht1))
        (div_nonneg (mul_nonneg hu (sub_nonneg.mpr hu1)) hk.le)) hk1.le
    have hy : y k j u - (1-t)^2 = e := by
      unfold e t x y
      field_simp
      ring
    refine ⟨ht,ht1,he,sub_nonneg.mp ((diff u).symm ▸ sq_nonneg _),hy,?_⟩
    intro s hs hs1
    rcases le_total s t with h | h
    · left
      exact sub_le_sub_left (pow_le_pow_left₀ hs h 2) _
    · right
      rw [← hy]
      exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hs1) (by linarith) 2) _
  · refine ⟨(k-j)/(k+1),div_nonneg (by linarith) hk1.le,
      (div_le_iff₀ hk1).mpr (by linarith),?_⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [diff, mul_div_cancel₀ _ hk1.ne', sub_self, zero_div, zero_pow (by decide : 2 ≠ 0)]
