import OMAStatements.S_mo_500209
import Mathlib
-- Credit: @pankajarm

theorem OMA.mo500209_sq (c : ℕ) (hc : ¬ IsSquare c) (r q : ℚ)
    (h : r * r = (c : ℚ) * (q * q)) : q = 0 := by
  by_contra hq
  apply hc
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨r / q, ?_⟩
  field_simp
  linarith

theorem OMA.mo500209_ns (c : ℕ) (hc : c = 2 ∨ c = 3 ∨ c = 6) : ¬ IsSquare c := by
  rintro ⟨k, hk⟩
  have : k ≤ 3 := by
    by_contra h
    push Not at h
    have : 16 ≤ k * k := by nlinarith
    omega
  interval_cases k <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  refine ⟨⟨0, 1, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro p q h
    rcases h with ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩
    · exact ⟨OMA.mo500209_sq 3 (OMA.mo500209_ns 3 (by norm_num)) (3 * s) p
          (by push_cast; linarith),
        OMA.mo500209_sq 3 (OMA.mo500209_ns 3 (by norm_num)) r q (by push_cast; linarith)⟩
    · exact ⟨OMA.mo500209_sq 2 (OMA.mo500209_ns 2 (by norm_num)) s p
          (by push_cast; linarith),
        OMA.mo500209_sq 2 (OMA.mo500209_ns 2 (by norm_num)) r q (by push_cast; linarith)⟩
    · exact ⟨OMA.mo500209_sq 6 (OMA.mo500209_ns 6 (by norm_num)) (3 * s) p
          (by push_cast; linarith),
        OMA.mo500209_sq 6 (OMA.mo500209_ns 6 (by norm_num)) r q (by push_cast; linarith)⟩
  · intro a b m n D hD
    have hd : ∀ x y z, 0 ≤ OMA.S_mo_500209.degree a b m n x y z := by
      intro x y z; rw [← hD]; exact Int.natCast_nonneg _
    unfold OMA.S_mo_500209.degree at hd
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have := hd 1 0 0
      nlinarith
    · subst ha
      have hb := hd 0 0 1
      have h1 := hd (m * (b + 1)) 0 1
      have h2 := hd 0 (n * (b + 1)) 1
      have hm : m = 0 := by
        by_contra hm
        have : 1 ≤ m * m := by nlinarith [mul_self_pos.mpr hm]
        nlinarith
      have hn : n = 0 := by
        by_contra hn
        have : 1 ≤ n * n := by nlinarith [mul_self_pos.mpr hn]
        nlinarith
      subst hm hn
      norm_num
    · have := hd m n a
      have h3 : 0 ≤ a * (a * b - m * m - n * n) := by nlinarith
      have := (mul_nonneg_iff_of_pos_left ha).mp h3
      linarith
