import OMAStatements.S_mo_374371_c2
import Mathlib

/-!
Disproof of `OMA.S_mo_374371_c2.main` (MathOverflow 374371, D. Serre's question, affirmative form).

Counterexample: `n = 4`, `k = 3`.  The cone `Γ = Γ_{3,4} = {σ₁ ≥ 0, σ₂ ≥ 0, σ₃ ≥ 0} ⊂ ℝ⁴`
is not self-dual for any bilinear form `⟨x, y⟩_α = x·y + α σ₁(x) σ₁(y)`, `α ∈ ℝ`:

* `α < 1/8`: `y = (-1, 3, 3, 3) ∈ Γ` (σ = 8, 18, 0) and `x = (1, 0, 0, 0) ∈ Γ` (σ = 1, 0, 0),
  but `⟨x, y⟩_α = 8 α - 1 < 0`; so `Γ ⊄ Γ^{*α}`.
* `α ≥ 1/8`: `y = (-1, 5, 5, -1)` has `σ₃(y) = -40 < 0`, so `y ∉ Γ`, but for every `x ∈ Γ`
  `⟨x, y⟩_α = 6 (x₁ + x₂) + (8 α - 1) σ₁(x) ≥ 0`, because the sum of any two coordinates of a
  point of `Γ_{3,4}` is nonnegative (lemma `two_sum_nonneg`); so `Γ^{*α} ⊄ Γ`.
-/

namespace OMA.W_mo_374371_c2

/-- The multiset of coordinates of a vector of `ℝ⁴`. -/
lemma coords4 (x : Fin 4 → ℝ) :
    (Finset.univ.val.map x) = x 0 ::ₘ x 1 ::ₘ x 2 ::ₘ x 3 ::ₘ 0 := by
  rw [Fin.univ_val_map]
  rfl

lemma esymm4_one (x : Fin 4 → ℝ) :
    (Finset.univ.val.map x).esymm 1 = x 0 + x 1 + x 2 + x 3 := by
  rw [coords4]
  simp [Multiset.esymm, Multiset.powersetCard_one]
  ring

lemma esymm4_two (x : Fin 4 → ℝ) :
    (Finset.univ.val.map x).esymm 2
      = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
  rw [coords4]
  simp [Multiset.esymm, Multiset.powersetCard_one]
  ring

lemma esymm4_three (x : Fin 4 → ℝ) :
    (Finset.univ.val.map x).esymm 3
      = x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3 := by
  rw [coords4]
  simp [Multiset.esymm, Multiset.powersetCard_one]
  ring

/-- Membership in `Γ_{3,4}` from the three explicit inequalities. -/
lemma mem_of (x : Fin 4 → ℝ) (h1 : 0 ≤ x 0 + x 1 + x 2 + x 3)
    (h2 : 0 ≤ x 0 * x 1 + x 0 * x 2 + x 0 * x 3 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3)
    (h3 : 0 ≤ x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 2 * x 3 + x 1 * x 2 * x 3) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 0 ≤ (Finset.univ.val.map x).esymm j := by
  intro j hj1 hj3
  interval_cases j
  · rw [esymm4_one]; exact h1
  · rw [esymm4_two]; exact h2
  · rw [esymm4_three]; exact h3

/-- Key inequality: on `Γ_{3,4}` the sum of two coordinates is nonnegative.
With `P = -(b + c)`, `u = a + d`:
`P² (P - 3u) = 4 σ₃ + 4 P σ₂ + (b - c)² (u + P)`. -/
lemma two_sum_nonneg (a b c d : ℝ) (h1 : 0 ≤ a + b + c + d)
    (h2 : 0 ≤ a * b + a * c + a * d + b * c + b * d + c * d)
    (h3 : 0 ≤ a * b * c + a * b * d + a * c * d + b * c * d) : 0 ≤ b + c := by
  by_contra hneg
  have hP : 0 < -(b + c) := by linarith [not_le.mp hneg]
  have key : 0 ≤ (b + c) ^ 2 * (-(b + c) - 3 * (a + d)) := by
    have e : (b + c) ^ 2 * (-(b + c) - 3 * (a + d))
        = 4 * (a * b * c + a * b * d + a * c * d + b * c * d)
          + 4 * (-(b + c) * (a * b + a * c + a * d + b * c + b * d + c * d))
          + (b - c) ^ 2 * ((a + d) + -(b + c)) := by ring
    rw [e]
    have t1 := mul_nonneg hP.le h2
    have t2 : 0 ≤ (b - c) ^ 2 * ((a + d) + -(b + c)) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hsq : 0 < (b + c) ^ 2 := by
    have := mul_pos hP hP
    nlinarith
  have h4 : 0 ≤ -(b + c) - 3 * (a + d) := by
    by_contra h
    have := mul_neg_of_pos_of_neg hsq (not_le.mp h)
    linarith
  linarith

lemma v0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
lemma v1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
lemma v2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
lemma v3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

/-- Membership in `Γ_{3,4}` for an explicitly given vector. -/
lemma mem_vec (a b c d : ℝ) (h1 : 0 ≤ a + b + c + d)
    (h2 : 0 ≤ a * b + a * c + a * d + b * c + b * d + c * d)
    (h3 : 0 ≤ a * b * c + a * b * d + a * c * d + b * c * d) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → 0 ≤ (Finset.univ.val.map ![a, b, c, d]).esymm j :=
  mem_of _ (by simpa only [v0, v1, v2, v3] using h1) (by simpa only [v0, v1, v2, v3] using h2)
    (by simpa only [v0, v1, v2, v3] using h3)

end OMA.W_mo_374371_c2

open OMA.W_mo_374371_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374371_c2.main) := by
  intro h
  obtain ⟨α, -, hα⟩ := h 4 (by norm_num) 3 (by norm_num) (by norm_num)
  rcases lt_or_ge α (1 / 8) with hlt | hge
  · -- `α < 1/8`: `(-1,3,3,3) ∈ Γ` pairs negatively with `(1,0,0,0) ∈ Γ`
    have hy := (hα ![-1, 3, 3, 3]).mpr
      (mem_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have hx := hy ![1, 0, 0, 0] (mem_vec _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    simp [Fin.sum_univ_four] at hx
    linarith
  · -- `α ≥ 1/8`: `(-1,5,5,-1) ∉ Γ` pairs nonnegatively with all of `Γ`
    have hy := (hα ![-1, 5, 5, -1]).mp (by
      intro x hx
      have h1 := hx 1 (by norm_num) (by norm_num)
      have h2 := hx 2 (by norm_num) (by norm_num)
      have h3 := hx 3 (by norm_num) (by norm_num)
      rw [esymm4_one] at h1
      rw [esymm4_two] at h2
      rw [esymm4_three] at h3
      have hbc := two_sum_nonneg (x 0) (x 1) (x 2) (x 3) h1 h2 h3
      have hα1 := mul_nonneg (sub_nonneg.mpr hge) h1
      simp [Fin.sum_univ_four]
      nlinarith)
    have h3 := hy 3 (by norm_num) (by norm_num)
    rw [esymm4_three] at h3
    simp only [v0, v1, v2, v3] at h3
    norm_num at h3
