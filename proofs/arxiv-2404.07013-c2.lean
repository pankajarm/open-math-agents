import OMAStatements.S_arxiv_2404_07013_c2
import Mathlib

namespace W03GfBm

open OMA.S_arxiv_2404_07013_c2

theorem pos_Z (a : ℝ → ℝ → ℝ) (ha : ∀ t x, 0 ≤ a t x) (α β H T x₀ : ℝ) (B : ℝ → ℝ)
    (hT : 0 ≤ T) (hx : 0 < x₀) (n : ℕ) : ∀ i, 0 < Zt a α β H T x₀ B n i := by
  intro i
  induction i with
  | zero => simpa [Zt] using hx
  | succ i ih =>
    rw [Zt]
    have hJ : 0 < Jt α β H T B (i * (T / n)) := Real.exp_pos _
    have hTn : 0 ≤ T / n := div_nonneg hT (Nat.cast_nonneg n)
    have : 0 ≤ T / n * Jt α β H T B (i * (T / n)) *
        a (i * (T / n)) (Zt a α β H T x₀ B n i / Jt α β H T B (i * (T / n))) :=
      mul_nonneg (mul_nonneg hTn hJ.le) (ha _ _)
    linarith

theorem zero_Z (α β H T x₀ : ℝ) (B : ℝ → ℝ) (n : ℕ) :
    ∀ i, Zt (fun _ _ => 0) α β H T x₀ B n i = x₀ := by
  intro i
  induction i with
  | zero => simp [Zt]
  | succ i ih => simp [Zt, ih]

theorem lin_Z (l α β H T x₀ : ℝ) (B : ℝ → ℝ) (n : ℕ) :
    ∀ i, Zt (fun _ x => l * x) α β H T x₀ B n i = x₀ * (1 + l * T / n) ^ i := by
  intro i
  induction i with
  | zero => simp [Zt]
  | succ i ih =>
    rw [Zt, ih]
    have hJ : Jt α β H T B (i * (T / n)) ≠ 0 := (Real.exp_pos _).ne'
    generalize Jt α β H T B (i * (T / n)) = j at hJ ⊢
    have e : j * (l * (x₀ * (1 + l * T / n) ^ i / j)) = l * (x₀ * (1 + l * T / n) ^ i) := by
      field_simp
    simp only [mul_assoc] at e ⊢
    rw [e]
    ring

theorem exp_div (x₀ c : ℝ) : x₀ / Real.exp (-c) = x₀ * Real.exp c := by
  rw [Real.exp_neg, div_inv_eq_mul]

end W03GfBm

open OMA.S_arxiv_2404_07013_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_07013_c2.main := by
  intro α β H T x₀ B
  refine ⟨?_, ?_, ?_⟩
  · intro a ha hT hx n
    unfold Xn
    exact div_pos (W03GfBm.pos_Z a ha α β H T x₀ B hT hx n n) (Real.exp_pos _)
  · intro n
    unfold Xn
    rw [W03GfBm.zero_Z]
    rw [show -α * T + 1 / 2 * β ^ 2 * T ^ (2 * H) - β * B T =
      -(α * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T) by ring, W03GfBm.exp_div]
  · intro l
    have hfun : (fun n : ℕ => Xn (fun _ x => l * x) α β H T x₀ B n) =
        fun n : ℕ => (1 + l * T / n) ^ n *
          (x₀ * Real.exp (α * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T)) := by
      funext n
      unfold Xn
      rw [W03GfBm.lin_Z, show -α * T + 1 / 2 * β ^ 2 * T ^ (2 * H) - β * B T =
        -(α * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T) by ring, W03GfBm.exp_div]
      ring
    rw [hfun]
    have hlim := (Real.tendsto_one_add_div_pow_exp (l * T)).mul_const
      (x₀ * Real.exp (α * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T))
    convert hlim using 2
    rw [show (α + l) * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T =
      l * T + (α * T - 1 / 2 * β ^ 2 * T ^ (2 * H) + β * B T) by ring, Real.exp_add]
    ring
