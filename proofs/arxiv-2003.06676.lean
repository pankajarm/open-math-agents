import OMAStatements.S_arxiv_2003_06676
import Mathlib

namespace OMA.W244

theorem half_bd {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (B : A)
    (hB : 0 ≤ B) : ‖B - algebraMap ℝ A (‖B‖ / 2)‖ ≤ ‖B‖ / 2 := by
  rcases subsingleton_or_nontrivial A with hs | hs
  · rw [Subsingleton.elim (B - algebraMap ℝ A (‖B‖ / 2)) 0, norm_zero]; positivity
  have hsa : IsSelfAdjoint B := IsSelfAdjoint.of_nonneg hB
  have e : B - algebraMap ℝ A (‖B‖ / 2) = cfc (fun x : ℝ => x - ‖B‖ / 2) B := by
    rw [cfc_sub (fun x : ℝ => x) (fun _ => ‖B‖ / 2) B, cfc_id' ℝ B, cfc_const (‖B‖ / 2) B]
  rw [e]
  refine norm_cfc_le (by positivity) fun x hx => ?_
  have h0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB hx
  have h1 : x ≤ ‖B‖ := (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end OMA.W244

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_06676.main := by
  intro H _ _ _ B C hB
  set b := algebraMap ℝ (H →L[ℂ] H) (‖B‖ / 2)
  have hb := OMA.W244.half_bd B hB
  have e1 : B * C - C * B = (B - b) * C - C * (B - b) := by
    rw [sub_mul, mul_sub, Algebra.commutes]; abel
  refine ⟨?_, fun hC => ?_⟩
  · rw [e1]
    calc ‖(B - b) * C - C * (B - b)‖ ≤ ‖(B - b) * C‖ + ‖C * (B - b)‖ := norm_sub_le _ _
      _ ≤ ‖B - b‖ * ‖C‖ + ‖C‖ * ‖B - b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * ‖C‖ + ‖C‖ * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ := by ring
  · set c := algebraMap ℝ (H →L[ℂ] H) (‖C‖ / 2)
    have hc := OMA.W244.half_bd C hC
    have e2 : B * C - C * B = (B - b) * (C - c) - (C - c) * (B - b) := by
      have h1 : b * C = C * b := Algebra.commutes _ _
      have h2 : c * B = B * c := Algebra.commutes _ _
      have h3 : b * c = c * b := Algebra.commutes _ _
      simp only [sub_mul, mul_sub]
      rw [h1, h2, h3]; abel
    rw [e2]
    calc ‖(B - b) * (C - c) - (C - c) * (B - b)‖
        ≤ ‖(B - b) * (C - c)‖ + ‖(C - c) * (B - b)‖ := norm_sub_le _ _
      _ ≤ ‖B - b‖ * ‖C - c‖ + ‖C - c‖ * ‖B - b‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖B‖ / 2 * (‖C‖ / 2) + ‖C‖ / 2 * (‖B‖ / 2) := by gcongr
      _ = ‖B‖ * ‖C‖ / 2 := by ring
