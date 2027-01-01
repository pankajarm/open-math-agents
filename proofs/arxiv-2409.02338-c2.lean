import OMAStatements.S_arxiv_2409_02338_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2409_02338_c2

private lemma localId (r : Row) (a b : Bool) :
    4 * (selected a b r * r.coeff) =
      r.coeff + sign a * (sign r.p * r.coeff) +
      sign b * (sign r.q * r.coeff) +
      sign a * sign b * (sign r.p * sign r.q * r.coeff) := by
  obtain ⟨p,q,t⟩ := r
  cases a <;> cases b <;> cases p <;> cases q <;> simp [sign,selected] <;> ring

private lemma transform (L : List Row) (a b : Bool) :
    4 * contribution L a b = mean L Row.coeff +
      sign a * mean L (fun r => sign r.p * r.coeff) +
      sign b * mean L (fun r => sign r.q * r.coeff) +
      sign a * sign b * mean L (fun r => sign r.p * sign r.q * r.coeff) := by
  unfold contribution mean
  simp only [← mul_div_assoc, ← add_div]
  congr 1
  induction L with
  | nil => simp [total]
  | cons r rs ih =>
    simp only [total]
    linarith only [localId r a b, ih]

private lemma signAbs (x : Bool) : |sign x| = 1 := by cases x <;> simp [sign]

private lemma combine {A B C D U V δ z : ℝ} {a b : Bool}
    (hz : 4*z = A + sign a * B + sign b * C + sign a * sign b * D)
    (h₀ : |A| ≤ δ) (h₁ : |B| ≤ δ) (h₂ : |C-U| ≤ δ) (h₃ : |D-V| ≤ δ) :
    |4*z - (sign b * U + sign a * sign b * V)| ≤ 4*δ := by
  have h := abs_add_le (A + sign a * B)
    (sign b * (C-U) + sign a * sign b * (D-V))
  refine le_trans ?_ (le_trans h ?_)
  · apply le_of_eq
    congr 1
    rw [hz]
    ring
  apply le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  simp only [abs_mul,signAbs,one_mul]
  linarith

private lemma divideBound {z M f δ : ℝ}
    (hd : δ ≤ 1 / 2) (hf : |4*f - 1| ≤ δ) (hz : |4*z - M| ≤ 4*δ) :
    0 < f ∧ |z/f - M| ≤ (8 + 2 * |M|) * δ := by
  have hp : 0 < f := by linarith [(abs_le.mp hf).1]
  have hd0 := (abs_nonneg _).trans hf
  have ha : 0 ≤ (8 + 2 * |M|) * δ := mul_nonneg (by linarith [abs_nonneg M]) hd0
  refine ⟨hp, ?_⟩
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h := abs_add_le (4*z - M) (-((4*f - 1)*M))
  rw [show 4*z-M + -((4*f-1)*M) = 4*(z-f*M) by ring,
    abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_neg, abs_mul] at h
  have hleft := mul_le_mul_of_nonneg_right hf (abs_nonneg M)
  have hright := mul_le_mul_of_nonneg_left (show 1 ≤ 8*f by linarith [(abs_le.mp hf).1]) ha
  linarith only [h,hleft,hright,hz]

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338_c2.main := by
  intro L a b U V δ hd hf h₀ h₁ h₂ h₃
  exact divideBound hd hf (combine (transform L a b) h₀ h₁ h₂ h₃)
