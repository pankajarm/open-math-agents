import OMAStatements.S_arxiv_1808_06667
import Mathlib

theorem OMA.W285.lip (b : Bool) (x y : ℝ) :
    |(if b then Real.sin else Real.cos) x - (if b then Real.sin else Real.cos) y| ≤ |x - y| := by
  cases b
  · exact Real.abs_cos_sub_cos_le x y
  · exact Real.abs_sin_sub_sin_le x y

open OMA.S_arxiv_1808_06667 in
theorem OMA.W285.diff (b : Bool) {k : ℕ} (u m n : Fin k → ℝ) (a₁ a₂ b₁ b₂ r : ℝ)
    (h1 : |a₁ - b₁| ≤ r) (h2 : |a₂ - b₂| ≤ r) :
    trigSum b u m n b₁ b₂ - r * gradientBound u m n ≤ trigSum b u m n a₁ a₂ := by
  unfold trigSum gradientBound
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  set g := (if b then Real.sin else Real.cos)
  have hl := OMA.W285.lip b (m i * a₁ + n i * a₂) (m i * b₁ + n i * b₂)
  have hx : |m i * a₁ + n i * a₂ - (m i * b₁ + n i * b₂)| ≤ (|m i| + |n i|) * r := by
    have : m i * a₁ + n i * a₂ - (m i * b₁ + n i * b₂) = m i * (a₁ - b₁) + n i * (a₂ - b₂) := by ring
    rw [this]
    calc _ ≤ |m i * (a₁ - b₁)| + |n i * (a₂ - b₂)| := abs_add_le _ _
      _ = |m i| * |a₁ - b₁| + |n i| * |a₂ - b₂| := by rw [abs_mul, abs_mul]
      _ ≤ |m i| * r + |n i| * r := by gcongr
      _ = _ := by ring
  have hd : |u i * g (m i * a₁ + n i * a₂) - u i * g (m i * b₁ + n i * b₂)| ≤
      r * (|u i| * (|m i| + |n i|)) := by
    rw [← mul_sub, abs_mul]
    calc |u i| * |g (m i * a₁ + n i * a₂) - g (m i * b₁ + n i * b₂)|
        ≤ |u i| * ((|m i| + |n i|) * r) := by gcongr; exact hl.trans hx
      _ = _ := by ring
  have := (abs_le.mp hd).1
  linarith

theorem OMA.W285.aux.{v} : ∀ {J : Type v} (k : J → ℕ) (useSine : J → Bool)
    (u m n : (j : J) → Fin (k j) → ℝ)
    (b₁ b₂ r : ℝ) (hr : 0 < r)
    (hcenter : ∀ j, 0 < OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) b₁ b₂)
    (hmargin : ∀ j, 0 < OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) b₁ b₂ -
      r * OMA.S_arxiv_1808_06667.gradientBound (u j) (m j) (n j)),
    ∀ a₁ a₂ : ℝ, |a₁ - b₁| ≤ r → |a₂ - b₂| ≤ r →
      ∀ j, 0 < OMA.S_arxiv_1808_06667.trigSum (useSine j) (u j) (m j) (n j) a₁ a₂ := by
  intro J k useSine u m n b₁ b₂ r _ _ hmargin a₁ a₂ h1 h2 j
  exact lt_of_lt_of_le (hmargin j) (OMA.W285.diff _ _ _ _ _ _ _ _ _ h1 h2)

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667.main := OMA.W285.aux

