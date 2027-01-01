import OMAStatements.S_arxiv_2609_33372_c2
import Mathlib

namespace C2Drift33372

open OMA.S_arxiv_2609_33372_c2

private lemma mSeq_one (r s c : ℝ) (u : ℕ → ℝ) : mSeq r s c u 1 = 0 := by
  simp [mSeq, zSeq]

private lemma mSeq_rec (r s c : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    mSeq r s c u (k + 2) =
      (r + s) * mSeq r s c u (k + 1) - r * s * mSeq r s c u k + c * u k := by
  have h1 : mSeq r s c u (k + 1) = s * mSeq r s c u k + c * zSeq r u k := rfl
  have h2 : mSeq r s c u (k + 2) = s * mSeq r s c u (k + 1) + c * zSeq r u (k + 1) := rfl
  have h3 : zSeq r u (k + 1) = r * zSeq r u k + u k := rfl
  rw [h2, h3]
  linear_combination (-r) * h1

private lemma swap_eq (r s c : ℝ) (u : ℕ → ℝ) : ∀ k, mSeq s r c u k = mSeq r s c u k := by
  have H : ∀ k, mSeq s r c u k = mSeq r s c u k ∧
      mSeq s r c u (k + 1) = mSeq r s c u (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by rw [mSeq_one, mSeq_one]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, mSeq_rec, mSeq_rec, ih.1, ih.2]
      ring
  exact fun k => (H k).1

private lemma impulse (r s c : ℝ) :
    mSeq r s c (fun k => if k = 0 then 1 else 0) 2 = c ∧
      mSeq r s c (fun k => if k = 0 then 1 else 0) 3 = (r + s) * c ∧
        mSeq r s c (fun k => if k = 0 then 1 else 0) 4 = ((r + s) ^ 2 - r * s) * c := by
  have e1 : mSeq r s c (fun k => if k = 0 then 1 else 0) 1 = 0 := mSeq_one _ _ _ _
  have e2 : mSeq r s c (fun k => if k = 0 then 1 else 0) 2 = c := by
    have h0 : mSeq r s c (fun k => if k = 0 then 1 else 0) 0 = 0 := rfl
    rw [show (2 : ℕ) = 0 + 2 from rfl, mSeq_rec, e1, h0]
    norm_num
  have e3 : mSeq r s c (fun k => if k = 0 then 1 else 0) 3 = (r + s) * c := by
    have h := mSeq_rec r s c (fun k => if k = 0 then 1 else 0) 1
    norm_num at h
    rw [h, e2, e1]
    ring
  have e4 : mSeq r s c (fun k => if k = 0 then 1 else 0) 4 = ((r + s) ^ 2 - r * s) * c := by
    have h := mSeq_rec r s c (fun k => if k = 0 then 1 else 0) 2
    norm_num at h
    rw [h, e3, e2]
    ring
  exact ⟨e2, e3, e4⟩

end C2Drift33372

open C2Drift33372 in
open OMA.S_arxiv_2609_33372_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_33372_c2.main := by
  refine ⟨impulse, ?_⟩
  intro r s c r' s' c' hc
  constructor
  · intro h
    obtain ⟨e2, e3, e4⟩ := impulse r s c
    obtain ⟨e2', e3', e4'⟩ := impulse r' s' c'
    have h2 := h (fun k => if k = 0 then 1 else 0) 2
    have h3 := h (fun k => if k = 0 then 1 else 0) 3
    have h4 := h (fun k => if k = 0 then 1 else 0) 4
    rw [e2', e2] at h2
    rw [e3', e3, h2] at h3
    rw [e4', e4, h2] at h4
    have hp : r' + s' = r + s := mul_right_cancel₀ hc h3
    have hq : r' * s' = r * s := by
      have h5 := mul_right_cancel₀ hc h4
      linear_combination (-1 : ℝ) * h5 + ((r' + s') + (r + s)) * hp
    have hfac : (r' - r) * (r' - s) = 0 := by linear_combination r' * hp - hq
    refine ⟨h2, ?_⟩
    rcases mul_eq_zero.1 hfac with h' | h'
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, hrs⟩ u k
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact swap_eq _ _ _ u k
