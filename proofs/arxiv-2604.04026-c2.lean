import OMAStatements.S_arxiv_2604_04026_c2
import Mathlib

/-! Proof: evaluate the error at the vertices and edge midpoints; the squared doubled area is
`Σ kᵢ² - 2 Σ kᵢkⱼ` with `kᵢⱼ = (pᵢ - pⱼ).1 (pᵢ - pⱼ).2`; explicit polynomial certificates bound it. -/

namespace Tri2604

open OMA.S_arxiv_2604_04026_c2

/-- Degree-three certificate (found by linear programming) for the midpoint relaxation. -/
lemma poly_gen (e d1 d2 d3 m1 m2 m3 : ℝ) (he : 0 < e) (a1 : -e ≤ d1) (b1 : d1 ≤ e)
    (a2 : -e ≤ d2) (b2 : d2 ≤ e) (a3 : -e ≤ d3) (b3 : d3 ≤ e) (a4 : -e ≤ m1) (b4 : m1 ≤ e)
    (a5 : -e ≤ m2) (b5 : m2 ≤ e) (a6 : -e ≤ m3) (b6 : m3 ≤ e) :
    (4 * m1 - 2 * (d1 + d2)) ^ 2 + (4 * m2 - 2 * (d1 + d3)) ^ 2 + (4 * m3 - 2 * (d2 + d3)) ^ 2
      - 2 * ((4 * m1 - 2 * (d1 + d2)) * (4 * m2 - 2 * (d1 + d3))
        + (4 * m1 - 2 * (d1 + d2)) * (4 * m3 - 2 * (d2 + d3))
        + (4 * m2 - 2 * (d1 + d3)) * (4 * m3 - 2 * (d2 + d3))) ≤ 192 * e ^ 2 := by
  have P1 : 0 ≤ e + d1 := by linarith
  have N1 : 0 ≤ e - d1 := by linarith
  have P2 : 0 ≤ e + d2 := by linarith
  have N2 : 0 ≤ e - d2 := by linarith
  have P3 : 0 ≤ e + d3 := by linarith
  have N3 : 0 ≤ e - d3 := by linarith
  have Q1 : 0 ≤ e + m1 := by linarith
  have R1 : 0 ≤ e - m1 := by linarith
  have Q2 : 0 ≤ e + m2 := by linarith
  have R2 : 0 ≤ e - m2 := by linarith
  have Q3 : 0 ≤ e + m3 := by linarith
  have R3 : 0 ≤ e - m3 := by linarith
  have key : 0 ≤ e * (192 * e ^ 2 - ((4 * m1 - 2 * (d1 + d2)) ^ 2 + (4 * m2 - 2 * (d1 + d3)) ^ 2
      + (4 * m3 - 2 * (d2 + d3)) ^ 2
      - 2 * ((4 * m1 - 2 * (d1 + d2)) * (4 * m2 - 2 * (d1 + d3))
        + (4 * m1 - 2 * (d1 + d2)) * (4 * m3 - 2 * (d2 + d3))
        + (4 * m2 - 2 * (d1 + d3)) * (4 * m3 - 2 * (d2 + d3))))) := by
    have h : e * (192 * e ^ 2 - ((4 * m1 - 2 * (d1 + d2)) ^ 2 + (4 * m2 - 2 * (d1 + d3)) ^ 2
      + (4 * m3 - 2 * (d2 + d3)) ^ 2
      - 2 * ((4 * m1 - 2 * (d1 + d2)) * (4 * m2 - 2 * (d1 + d3))
        + (4 * m1 - 2 * (d1 + d2)) * (4 * m3 - 2 * (d2 + d3))
        + (4 * m2 - 2 * (d1 + d3)) * (4 * m3 - 2 * (d2 + d3))))) =
      8 * ((e + d1) * (e + d1) * (e - d1)) + 8 * ((e + d1) * (e + d1) * (e - m3))
      + 8 * ((e + d1) * (e + d2) * (e + d3)) + 8 * ((e + d1) * (e - d1) * (e - d1))
      + 8 * ((e + d2) * (e + d2) * (e - m2)) + 16 * ((e + d2) * (e + m1) * (e - m1))
      + 8 * ((e + d2) * (e + m3) * (e - d2)) + 8 * ((e + d2) * (e - d2) * (e - m3))
      + 8 * ((e + d3) * (e - m1) * (e - m1)) + 8 * ((e + m1) * (e + m1) * (e - d3))
      + 16 * ((e + m1) * (e + m2) * (e + m3)) + 16 * ((e + m1) * (e - d2) * (e - m1))
      + 8 * ((e + m2) * (e + m3) * (e - m2)) + 8 * ((e + m2) * (e - d2) * (e - d2))
      + 8 * ((e + m2) * (e - m2) * (e - m3)) + 8 * ((e + m3) * (e + m3) * (e - m3))
      + 8 * ((e + m3) * (e - d1) * (e - d1)) + 8 * ((e + m3) * (e - m3) * (e - m3))
      + 8 * ((e - d1) * (e - d2) * (e - d3)) + 16 * ((e - m1) * (e - m2) * (e - m3)) := by ring
    rw [h]; positivity
  have := (mul_nonneg_iff_of_pos_left he).1 key
  linarith

/-- Certificate for the constant-deviation case: `x i = m i - Δ ∈ [-(e+Δ), e-Δ]`. -/
lemma poly_const (e D m1 m2 m3 : ℝ) (he : 0 < e) (_a0 : -e ≤ D) (_b0 : D ≤ e)
    (a4 : -e ≤ m1) (b4 : m1 ≤ e) (a5 : -e ≤ m2) (b5 : m2 ≤ e) (a6 : -e ≤ m3) (b6 : m3 ≤ e) :
    3 * ((4 * (m1 - D)) ^ 2 + (4 * (m2 - D)) ^ 2 + (4 * (m3 - D)) ^ 2
      - 2 * ((4 * (m1 - D)) * (4 * (m2 - D)) + (4 * (m1 - D)) * (4 * (m3 - D))
        + (4 * (m2 - D)) * (4 * (m3 - D)))) ≤ 256 * e ^ 2 := by
  set x1 := m1 - D
  set x2 := m2 - D
  set x3 := m3 - D
  have P1 : 0 ≤ x1 + (e + D) := by simp only [x1]; linarith
  have N1 : 0 ≤ (e - D) - x1 := by simp only [x1]; linarith
  have P2 : 0 ≤ x2 + (e + D) := by simp only [x2]; linarith
  have N2 : 0 ≤ (e - D) - x2 := by simp only [x2]; linarith
  have P3 : 0 ≤ x3 + (e + D) := by simp only [x3]; linarith
  have N3 : 0 ≤ (e - D) - x3 := by simp only [x3]; linarith
  have V1 : 0 ≤ 9 * D ^ 2 - 18 * D * e + 25 * e ^ 2 := by nlinarith [sq_nonneg (D - e)]
  have V8 : 0 ≤ 9 * D ^ 2 + 18 * D * e + 25 * e ^ 2 := by nlinarith [sq_nonneg (D + e)]
  have key : 0 ≤ 24 * e ^ 3 * (16 * e ^ 2 - 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2
      - 2 * (x1 * x2 + x1 * x3 + x2 * x3))) := by
    have h : 24 * e ^ 3 * (16 * e ^ 2 - 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2
      - 2 * (x1 * x2 + x1 * x3 + x2 * x3))) =
      72 * e ^ 3 * ((x1 + (e + D)) * ((e - D) - x1) + (x2 + (e + D)) * ((e - D) - x2)
        + (x3 + (e + D)) * ((e - D) - x3))
      + 3 * ((9 * D ^ 2 - 18 * D * e + 25 * e ^ 2)
          * ((x1 + (e + D)) * (x2 + (e + D)) * (x3 + (e + D)))
        + (3 * D - e) ^ 2 * ((x1 + (e + D)) * (x2 + (e + D)) * ((e - D) - x3))
        + (3 * D - e) ^ 2 * ((x1 + (e + D)) * ((e - D) - x2) * (x3 + (e + D)))
        + (3 * D + e) ^ 2 * ((x1 + (e + D)) * ((e - D) - x2) * ((e - D) - x3))
        + (3 * D - e) ^ 2 * (((e - D) - x1) * (x2 + (e + D)) * (x3 + (e + D)))
        + (3 * D + e) ^ 2 * (((e - D) - x1) * (x2 + (e + D)) * ((e - D) - x3))
        + (3 * D + e) ^ 2 * (((e - D) - x1) * ((e - D) - x2) * (x3 + (e + D)))
        + (9 * D ^ 2 + 18 * D * e + 25 * e ^ 2)
          * (((e - D) - x1) * ((e - D) - x2) * ((e - D) - x3))) := by ring
    rw [h]; positivity
  have h3 : 0 < 24 * e ^ 3 := by positivity
  have := (mul_nonneg_iff_of_pos_left h3).1 key
  nlinarith


lemma poly_gen' (e d1 d2 d3 m1 m2 m3 : ℝ) (he : 0 ≤ e) (a1 : -e ≤ d1) (b1 : d1 ≤ e)
    (a2 : -e ≤ d2) (b2 : d2 ≤ e) (a3 : -e ≤ d3) (b3 : d3 ≤ e) (a4 : -e ≤ m1) (b4 : m1 ≤ e)
    (a5 : -e ≤ m2) (b5 : m2 ≤ e) (a6 : -e ≤ m3) (b6 : m3 ≤ e) :
    (4 * m1 - 2 * (d1 + d2)) ^ 2 + (4 * m2 - 2 * (d1 + d3)) ^ 2 + (4 * m3 - 2 * (d2 + d3)) ^ 2
      - 2 * ((4 * m1 - 2 * (d1 + d2)) * (4 * m2 - 2 * (d1 + d3))
        + (4 * m1 - 2 * (d1 + d2)) * (4 * m3 - 2 * (d2 + d3))
        + (4 * m2 - 2 * (d1 + d3)) * (4 * m3 - 2 * (d2 + d3))) ≤ 192 * e ^ 2 := by
  rcases he.lt_or_eq with he | he
  · exact poly_gen e d1 d2 d3 m1 m2 m3 he a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6
  · subst he
    have : d1 = 0 := by linarith
    have : d2 = 0 := by linarith
    have : d3 = 0 := by linarith
    have : m1 = 0 := by linarith
    have : m2 = 0 := by linarith
    have : m3 = 0 := by linarith
    subst_vars; norm_num

lemma poly_const' (e D m1 m2 m3 : ℝ) (he : 0 ≤ e) (a0 : -e ≤ D) (b0 : D ≤ e)
    (a4 : -e ≤ m1) (b4 : m1 ≤ e) (a5 : -e ≤ m2) (b5 : m2 ≤ e) (a6 : -e ≤ m3) (b6 : m3 ≤ e) :
    3 * ((4 * (m1 - D)) ^ 2 + (4 * (m2 - D)) ^ 2 + (4 * (m3 - D)) ^ 2
      - 2 * ((4 * (m1 - D)) * (4 * (m2 - D)) + (4 * (m1 - D)) * (4 * (m3 - D))
        + (4 * (m2 - D)) * (4 * (m3 - D)))) ≤ 256 * e ^ 2 := by
  rcases he.lt_or_eq with he | he
  · exact poly_const e D m1 m2 m3 he a0 b0 a4 b4 a5 b5 a6 b6
  · subst he
    have : D = 0 := by linarith
    have : m1 = 0 := by linarith
    have : m2 = 0 := by linarith
    have : m3 = 0 := by linarith
    subst_vars; norm_num

lemma mem_tri (p₁ p₂ p₃ : ℝ × ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : a • p₁ + b • p₂ + c • p₃ ∈ triangle p₁ p₂ p₃ :=
  ⟨a, b, c, ha, hb, hc, h, rfl⟩

lemma val (ε c₀ c₁ c₂ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ) (h : IsApprox ε c₀ c₁ c₂ p₁ p₂ p₃)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    -ε ≤ c₀ + c₁ * (a * p₁.1 + b * p₂.1 + c * p₃.1) + c₂ * (a * p₁.2 + b * p₂.2 + c * p₃.2)
        - (a * p₁.1 + b * p₂.1 + c * p₃.1) * (a * p₁.2 + b * p₂.2 + c * p₃.2) ∧
      c₀ + c₁ * (a * p₁.1 + b * p₂.1 + c * p₃.1) + c₂ * (a * p₁.2 + b * p₂.2 + c * p₃.2)
        - (a * p₁.1 + b * p₂.1 + c * p₃.1) * (a * p₁.2 + b * p₂.2 + c * p₃.2) ≤ ε := by
  have := h _ (mem_tri p₁ p₂ p₃ a b c ha hb hc hs)
  rw [abs_le] at this
  simpa [aff, F] using this

lemma cc (e d1 d2 d3 m1 m2 m3 X : ℝ) (he : 0 ≤ e)
    (hX : X = (4 * m1 - 2 * (d1 + d2)) ^ 2 + (4 * m2 - 2 * (d1 + d3)) ^ 2 + (4 * m3 - 2 * (d2 + d3)) ^ 2
      - 2 * ((4 * m1 - 2 * (d1 + d2)) * (4 * m2 - 2 * (d1 + d3))
        + (4 * m1 - 2 * (d1 + d2)) * (4 * m3 - 2 * (d2 + d3))
        + (4 * m2 - 2 * (d1 + d3)) * (4 * m3 - 2 * (d2 + d3))))
    (h2 : d1 = d2) (h3 : d1 = d3) (a0 : -e ≤ d1) (b0 : d1 ≤ e)
    (a4 : -e ≤ m1) (b4 : m1 ≤ e) (a5 : -e ≤ m2) (b5 : m2 ≤ e) (a6 : -e ≤ m3) (b6 : m3 ≤ e) :
    3 * (X / 2 ^ 2) ≤ 64 * e ^ 2 := by
  subst h2 h3 hX
  have := poly_const' e d1 m1 m2 m3 he a0 b0 a4 b4 a5 b5 a6 b6
  linarith

end Tri2604

namespace Tri2604
open OMA.S_arxiv_2604_04026_c2

lemma part1 : ∀ (ε c₀ c₁ c₂ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ), IsApprox ε c₀ c₁ c₂ p₁ p₂ p₃ →
      area p₁ p₂ p₃ ^ 2 ≤ 48 * ε ^ 2 := by
  intro ε c₀ c₁ c₂ p₁ p₂ p₃ h
  obtain ⟨x1, y1⟩ := p₁; obtain ⟨x2, y2⟩ := p₂; obtain ⟨x3, y3⟩ := p₃
  have v1 := val ε c₀ c₁ c₂ _ _ _ h 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2 := val ε c₀ c₁ c₂ _ _ _ h 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 := val ε c₀ c₁ c₂ _ _ _ h 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v12 := val ε c₀ c₁ c₂ _ _ _ h (1/2) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v13 := val ε c₀ c₁ c₂ _ _ _ h (1/2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v23 := val ε c₀ c₁ c₂ _ _ _ h 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at v1 v2 v3 v12 v13 v23
  have he : 0 ≤ ε := by linarith [v1.1, v1.2]
  have P := poly_gen' ε (c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2)
    (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)
    (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2))
    (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3))
    (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3))
    he (by linarith [v1.1]) (by linarith [v1.2]) (by linarith [v2.1]) (by linarith [v2.2])
    (by linarith [v3.1]) (by linarith [v3.2]) (by linarith [v12.1]) (by linarith [v12.2])
    (by linarith [v13.1]) (by linarith [v13.2]) (by linarith [v23.1]) (by linarith [v23.2])
  simp only [area]
  rw [div_pow, sq_abs]
  have E : ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) ^ 2 =
    (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2))) ^ 2
    + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3))) ^ 2
    + (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3))) ^ 2
    - 2 * ((4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2)))
        * (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
      + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2)))
        * (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
      + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
        * (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))) := by
    ring
  rw [E]; linarith

lemma part2 : ∀ (ε c₀ c₁ c₂ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ), IsApprox ε c₀ c₁ c₂ p₁ p₂ p₃ →
      aff c₀ c₁ c₂ p₁ - F p₁ = aff c₀ c₁ c₂ p₂ - F p₂ →
      aff c₀ c₁ c₂ p₁ - F p₁ = aff c₀ c₁ c₂ p₃ - F p₃ →
      3 * area p₁ p₂ p₃ ^ 2 ≤ 64 * ε ^ 2 := by
  intro ε c₀ c₁ c₂ p₁ p₂ p₃ h h2 h3
  obtain ⟨x1, y1⟩ := p₁; obtain ⟨x2, y2⟩ := p₂; obtain ⟨x3, y3⟩ := p₃
  have v1 := val ε c₀ c₁ c₂ _ _ _ h 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v2 := val ε c₀ c₁ c₂ _ _ _ h 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v3 := val ε c₀ c₁ c₂ _ _ _ h 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v12 := val ε c₀ c₁ c₂ _ _ _ h (1/2) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v13 := val ε c₀ c₁ c₂ _ _ _ h (1/2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v23 := val ε c₀ c₁ c₂ _ _ _ h 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at v1 v2 v3 v12 v13 v23
  have he : 0 ≤ ε := by linarith [v1.1, v1.2]
  have B1l : -ε ≤ c₀ + c₁ * x1 + c₂ * y1 - x1 * y1 := by linarith [v1.1]
  have B1u : c₀ + c₁ * x1 + c₂ * y1 - x1 * y1 ≤ ε := by linarith [v1.2]
  have B2l : -ε ≤ c₀ + c₁ * x2 + c₂ * y2 - x2 * y2 := by linarith [v2.1]
  have B2u : c₀ + c₁ * x2 + c₂ * y2 - x2 * y2 ≤ ε := by linarith [v2.2]
  have B3l : -ε ≤ c₀ + c₁ * x3 + c₂ * y3 - x3 * y3 := by linarith [v3.1]
  have B3u : c₀ + c₁ * x3 + c₂ * y3 - x3 * y3 ≤ ε := by linarith [v3.2]
  have B4l : -ε ≤ c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2) := by linarith [v12.1]
  have B4u : c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2) ≤ ε := by linarith [v12.2]
  have B5l : -ε ≤ c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3) := by linarith [v13.1]
  have B5u : c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3) ≤ ε := by linarith [v13.2]
  have B6l : -ε ≤ c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3) := by linarith [v23.1]
  have B6u : c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3) ≤ ε := by linarith [v23.2]
  simp only [aff, F] at h2 h3
  simp only [area]
  rw [div_pow, sq_abs]
  have E : ((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) ^ 2 =
    (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2))) ^ 2
    + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3))) ^ 2
    + (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3))) ^ 2
    - 2 * ((4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2)))
        * (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
      + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x2) + c₂ * (1/2 * y1 + 1/2 * y2) - (1/2 * x1 + 1/2 * x2) * (1/2 * y1 + 1/2 * y2)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x2 + c₂ * y2 - x2 * y2)))
        * (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
      + (4 * (c₀ + c₁ * (1/2 * x1 + 1/2 * x3) + c₂ * (1/2 * y1 + 1/2 * y3) - (1/2 * x1 + 1/2 * x3) * (1/2 * y1 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x1 + c₂ * y1 - x1 * y1) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))
        * (4 * (c₀ + c₁ * (1/2 * x2 + 1/2 * x3) + c₂ * (1/2 * y2 + 1/2 * y3) - (1/2 * x2 + 1/2 * x3) * (1/2 * y2 + 1/2 * y3)) - 2 * ((c₀ + c₁ * x2 + c₂ * y2 - x2 * y2) + (c₀ + c₁ * x3 + c₂ * y3 - x3 * y3)))) := by
    ring
  exact cc ε _ _ _ _ _ _ _ he E h2 h3 B1l B1u B4l B4u B5l B5u B6l B6u

lemma part3 : ∀ r : ℝ, 0 < r → ∃ (c₀ c₁ c₂ : ℝ) (p₁ p₂ p₃ : ℝ × ℝ),
      IsApprox (3 * r ^ 2) c₀ c₁ c₂ p₁ p₂ p₃ ∧
      aff c₀ c₁ c₂ p₁ - F p₁ = r ^ 2 ∧ aff c₀ c₁ c₂ p₂ - F p₂ = r ^ 2 ∧
      aff c₀ c₁ c₂ p₃ - F p₃ = r ^ 2 ∧
      3 * area p₁ p₂ p₃ ^ 2 = 64 * (3 * r ^ 2) ^ 2 := by
  intro r hr
  obtain ⟨s, hs3⟩ : ∃ s : ℝ, s ^ 2 = 3 := ⟨Real.sqrt 3, Real.sq_sqrt (by norm_num)⟩
  refine ⟨r ^ 2, r * (12 - 4 * s) / 3, r * (3 + s) / 6, (0, 0), (r, 8 * r),
    ((2 + s) * r, (16 - 8 * s) * r), ?_, ?_, ?_, ?_, ?_⟩
  · rintro q ⟨a, b, c, ha, hb, hc, habc, rfl⟩
    have key : aff (r ^ 2) (r * (12 - 4 * s) / 3) (r * (3 + s) / 6)
        (a • ((0 : ℝ), (0 : ℝ)) + b • (r, 8 * r) + c • ((2 + s) * r, (16 - 8 * s) * r)) -
        F (a • ((0 : ℝ), (0 : ℝ)) + b • (r, 8 * r) + c • ((2 + s) * r, (16 - 8 * s) * r)) =
        r ^ 2 * (1 + 8 * (b + c) - 8 * (b + c) ^ 2 - 16 * (b * c)) := by
      simp only [aff, F, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
      linear_combination (8 * c ^ 2 * r ^ 2 - 8 / 3 * c * r ^ 2) * hs3
    rw [key, abs_le]
    have hr2 : 0 < r ^ 2 := by positivity
    have hbc : 0 ≤ b * c := mul_nonneg hb hc
    have ht : b + c ≤ 1 := by linarith
    have u1 : 1 + 8 * (b + c) - 8 * (b + c) ^ 2 - 16 * (b * c) ≤ 3 := by
      linarith [sq_nonneg (b + c - 1 / 2)]
    have u2 : -3 ≤ 1 + 8 * (b + c) - 8 * (b + c) ^ 2 - 16 * (b * c) := by
      linarith [sq_nonneg (b - c), mul_nonneg (sub_nonneg.2 ht) (by linarith : (0:ℝ) ≤ 1 + 3 * (b + c))]
    constructor
    · linarith [mul_le_mul_of_nonneg_left u2 hr2.le]
    · linarith [mul_le_mul_of_nonneg_left u1 hr2.le]
  · simp [aff, F]
  · simp only [aff, F]; ring
  · simp only [aff, F]; linear_combination (16 / 3 * r ^ 2) * hs3
  · simp only [area]
    rw [div_pow, sq_abs]
    linear_combination 192 * r ^ 4 * hs3

end Tri2604

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026_c2.main :=
  ⟨Tri2604.part1, Tri2604.part2, Tri2604.part3⟩
