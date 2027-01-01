import OMAStatements.S_arxiv_2309_16872_c2
import Mathlib

namespace C2AF2309

private lemma core (x y z : ℝ) (h1 : 0 < x → 0 < z → 0 ≤ y) (h2 : x < 0 → z < 0 → y ≤ 0) :
    0 ≤ (x + y + z) ^ 2 - 4 * x * z := by
  rcases le_or_gt (x * z) 0 with h | h
  · nlinarith [sq_nonneg (x + y + z)]
  · rcases le_or_gt 0 x with hx | hx
    · have hx' : 0 < x := lt_of_le_of_ne hx (by rintro rfl; simp at h)
      have hz : 0 < z := by
        by_contra hcon
        push_neg at hcon
        nlinarith [mul_nonneg hx'.le (neg_nonneg.2 hcon)]
      have hy := h1 hx' hz
      nlinarith [sq_nonneg (x - z)]
    · have hz : z < 0 := by
        by_contra hcon
        push_neg at hcon
        nlinarith [mul_nonneg (neg_nonneg.2 hx.le) hcon]
      have hy := h2 hx hz
      nlinarith [sq_nonneg (x - z)]

private lemma af3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    4 * (a1 * a2 * c3 + a1 * a3 * c2 + a2 * a3 * c1) *
        (b1 * b2 * c3 + b1 * b3 * c2 + b2 * b3 * c1) ≤
      (a1 * (b2 * c3 + b3 * c2) + a2 * (b1 * c3 + b3 * c1) + a3 * (b1 * c2 + b2 * c1)) ^ 2 := by
  have key := core (c1 * (a3 * b2 - a2 * b3)) (c2 * (a3 * b1 - a1 * b3))
    (c3 * (a2 * b1 - a1 * b2)) ?_ ?_
  · nlinarith [key]
  · intro hx hz
    have hp : 0 < a3 * b2 - a2 * b3 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg hc1 (neg_nonneg.2 hcon)]
    have hr : 0 < a2 * b1 - a1 * b2 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg hc3 (neg_nonneg.2 hcon)]
    have hb2' : 0 < b2 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg ha2 hb3, mul_nonneg ha3 (neg_nonneg.2 hcon)]
    have hq : 0 ≤ a3 * b1 - a1 * b3 := by
      have hbb : 0 ≤ b2 * (a3 * b1 - a1 * b3) := by
        linarith [mul_nonneg hb1 hp.le, mul_nonneg hb3 hr.le]
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_pos hb2' (neg_pos.2 hcon)]
    exact mul_nonneg hc2 hq
  · intro hx hz
    have hp : a3 * b2 - a2 * b3 < 0 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg hc1 hcon]
    have hr : a2 * b1 - a1 * b2 < 0 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg hc3 hcon]
    have ha2' : 0 < a2 := by
      by_contra hcon
      push_neg at hcon
      linarith [mul_nonneg ha3 hb2, mul_nonneg (neg_nonneg.2 hcon) hb3]
    have hq : a3 * b1 - a1 * b3 ≤ 0 := by
      have haa : a2 * (a3 * b1 - a1 * b3) ≤ 0 := by
        linarith [mul_nonneg ha1 (neg_nonneg.2 hp.le), mul_nonneg ha3 (neg_nonneg.2 hr.le)]
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_pos ha2' hcon]
    linarith [mul_nonneg hc2 (neg_nonneg.2 hq)]

end C2AF2309

open C2AF2309 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16872_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    simp only [OMA.S_arxiv_2309_16872_c2.V]
    ring
  · intro a b c
    refine ⟨?_, ?_⟩ <;> (simp only [OMA.S_arxiv_2309_16872_c2.V]; ring)
  · intro a b c ha hb hc
    have h := af3 (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2)
      (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2) (hc 0) (hc 1) (hc 2)
    simp only [OMA.S_arxiv_2309_16872_c2.V]
    nlinarith [h]
  · intro a c t
    simp only [OMA.S_arxiv_2309_16872_c2.V, Pi.smul_apply, smul_eq_mul]
    ring
