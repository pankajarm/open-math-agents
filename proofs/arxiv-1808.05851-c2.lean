import OMAStatements.S_arxiv_1808_05851_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1808_05851_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_05851_c2.main := by
  intro K inst h3 perfect
  have cube (a b : K) : (a+b)^3 = a^3 + b^3 := by
    calc
      _ = a^3 + b^3 + 3 * (a*b*(a+b)) := by ring
      _ = _ := by rw [h3, zero_mul, add_zero]
  have rel (s y z : K) :
      surface (s^3) y z ↔ y * (s^9 - s) = (z + s*y)^3 - (z+s*y) := by
    unfold surface
    rw [cube]
    have he : y * (s^9 - s) - (z^3 + (s*y)^3 - (z+s*y)) =
        -(s^3 * y^3 - y * (s^3)^3 - (z - z^3)) := by ring
    exact sub_eq_zero.symm.trans ((neg_eq_zero.symm.trans (iff_of_eq (congrArg (· = 0) he.symm))).trans sub_eq_zero)
  constructor
  · intro s t hs
    rw [rel, sub_add_cancel]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hs)
  · intro x y z h hx
    obtain ⟨s, rfl⟩ := perfect x
    have hs : s^9 ≠ s := by
      intro e
      apply hx
      calc
        (s^3)^9 = (s^9)^3 := by ring
        _ = s^3 := by rw [e]
    have hy : coord s (z+s*y) = y :=
      (div_eq_iff (sub_ne_zero.mpr hs)).mpr ((rel s y z).mp h).symm
    exact ⟨s, z+s*y, hs, rfl, hy, by rw [hy, add_sub_cancel_right]⟩
