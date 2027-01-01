import OMAStatements.S_arxiv_2309_14648_c2
import Mathlib

namespace KD2_2309_14648

open OMA.S_arxiv_2309_14648_c2

/-- One data constraint, rewritten in terms of the error `d = a - b`. -/
lemma constr {x w : ℕ → ℝ} {a b wbar : ℝ} (hx : ∀ t, x (t + 1) = a * x t + w t) (t : ℕ)
    (h : |x (t + 1) - b * x t| ≤ wbar) : |(a - b) * x t + w t| ≤ wbar := by
  have : x (t + 1) - b * x t = (a - b) * x t + w t := by rw [hx t]; ring
  rwa [this] at h

/-- Upper bound from a time where the noise is near its bound in the direction of the state. -/
lemma upper {xt wt d wbar ε m : ℝ} (hm : 0 < m) (hxm : m ≤ |xt|)
    (hc : |d * xt + wt| ≤ wbar) (hw : |wt| ≤ wbar) (hn : (wbar - ε) * |xt| ≤ wt * xt) :
    d * m ≤ ε := by
  have hxpos : 0 < |xt| := lt_of_lt_of_le hm hxm
  have h1 : (d * xt + wt) * xt ≤ wbar * |xt| := by
    calc (d * xt + wt) * xt ≤ |(d * xt + wt) * xt| := le_abs_self _
      _ = |d * xt + wt| * |xt| := abs_mul _ _
      _ ≤ wbar * |xt| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hsq : xt * xt = |xt| * |xt| := (abs_mul_abs_self xt).symm
  have h2 : d * |xt| * |xt| ≤ ε * |xt| := by
    have e1 : d * |xt| * |xt| = d * (xt * xt) := by rw [hsq]; ring
    have e2 : (d * xt + wt) * xt = d * (xt * xt) + wt * xt := by ring
    rw [e1]; linarith
  have h3 : d * |xt| ≤ ε := le_of_mul_le_mul_right h2 hxpos
  have hwx : wt * xt ≤ wbar * |xt| := by
    calc wt * xt ≤ |wt * xt| := le_abs_self _
      _ = |wt| * |xt| := abs_mul _ _
      _ ≤ wbar * |xt| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have hε : 0 ≤ ε := by
    have : 0 ≤ ε * |xt| := by nlinarith
    exact nonneg_of_mul_nonneg_left this hxpos
  rcases le_or_gt d 0 with hd | hd
  · nlinarith
  · nlinarith

/-- Lower bound from a time where the noise is near its bound against the direction of the state. -/
lemma lower {xt wt d wbar ε m : ℝ} (hm : 0 < m) (hxm : m ≤ |xt|)
    (hc : |d * xt + wt| ≤ wbar) (hw : |wt| ≤ wbar) (hn : wt * xt ≤ -((wbar - ε) * |xt|)) :
    -d * m ≤ ε := by
  have hc' : |(-d) * xt + (-wt)| ≤ wbar := by
    have : (-d) * xt + (-wt) = -(d * xt + wt) := by ring
    rw [this, abs_neg]; exact hc
  have hw' : |-wt| ≤ wbar := by rw [abs_neg]; exact hw
  have hn' : (wbar - ε) * |xt| ≤ (-wt) * xt := by linarith
  exact upper hm hxm hc' hw' hn'

end KD2_2309_14648

open OMA.S_arxiv_2309_14648_c2 KD2_2309_14648 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_14648_c2.main := by
  intro x w a wbar hx hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T t _
    have : x (t + 1) - a * x t = w t := by rw [hx t]; ring
    rw [this]; exact hw t
  · intro T T' hTT' b hb t ht
    exact hb t (lt_of_lt_of_le ht hTT')
  · intro T b hb t ht
    have hc := constr hx t (hb t ht)
    have h1 : |(a - b) * x t| ≤ 2 * wbar := by
      calc |(a - b) * x t| = |((a - b) * x t + w t) - w t| := by ring_nf
        _ ≤ |(a - b) * x t + w t| + |w t| := abs_sub _ _
        _ ≤ 2 * wbar := by linarith [hw t]
    rw [abs_mul, abs_sub_comm] at h1
    exact h1
  · intro T t s ε m hm ht hs hxt hxs hnt hns b hb
    have hct := constr hx t (hb t ht)
    have hcs := constr hx s (hb s hs)
    have hu := upper hm hxt hct (hw t) hnt
    have hl := lower hm hxs hcs (hw s) hns
    rw [abs_le]
    constructor
    · have key : a - b ≤ ε / m := by rw [le_div_iff₀ hm]; linarith
      linarith
    · rw [le_div_iff₀ hm]
      linarith
