import OMAStatements.S_mo_476071_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_476071_c2

theorem OMA.solution : type_of% @OMA.S_mo_476071_c2.main := by
  constructor
  · intro I p q a
    have h₁ : rapid p q a → mixed p q a := by
      intro h r s
      obtain ⟨C,hC⟩ := h (r+s)
      refine ⟨C, fun i => le_trans ?_ (hC i)⟩
      have hp : 0 ≤ freq p i := abs_nonneg _
      have hq : 0 ≤ freq q i := abs_nonneg _
      rw [pow_add]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul (pow_le_pow_left₀ hp (le_add_of_nonneg_right hq) r)
        (pow_le_pow_left₀ hq (le_add_of_nonneg_left hp) s)
        (pow_nonneg hq _) (pow_nonneg (add_nonneg hp hq) _)
    have h₂ : mixed p q a → axis p a ∧ axis q a := by
      intro h
      exact ⟨fun n => by simpa using h n 0, fun n => by simpa using h 0 n⟩
    have h₃ : axis p a ∧ axis q a → rapid p q a := by
      rintro ⟨h,g⟩ n
      obtain ⟨C,hC⟩ := h n
      obtain ⟨D,hD⟩ := g n
      refine ⟨2 ^ n * max C D, fun i => ?_⟩
      have hp : 0 ≤ freq p i := abs_nonneg _
      have hq : 0 ≤ freq q i := abs_nonneg _
      have b : freq p i + freq q i ≤ 2 * max (freq p i) (freq q i) := by
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      refine le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (add_nonneg hp hq) b n) (abs_nonneg (a i))) ?_
      rw [mul_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (freq p i) (freq q i) with hle | hle
      · rw [max_eq_right hle]
        exact (hD i).trans (le_max_right _ _)
      · rw [max_eq_left hle]
        exact (hC i).trans (le_max_left _ _)
    exact ⟨⟨h₁, h₃ ∘ h₂⟩, ⟨h₂, h₁ ∘ h₃⟩⟩
  · dsimp only
    have ha (k : ℕ) : |((1 : ℝ) / 2) ^ k| = (1 / 2 : ℝ) ^ k :=
      abs_of_nonneg (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [ha]
      exact summable_geometric_two
    · intro n
      refine ⟨1, fun k => ?_⟩
      simp only [freq, Int.cast_zero, abs_zero, ha]
      apply mul_le_one₀ (pow_le_one₀ le_rfl zero_le_one)
      · positivity
      · exact pow_le_one₀ (by norm_num) (by norm_num)
    · intro h
      obtain ⟨C,hC⟩ := h 2
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
      specialize hC k
      simp only [freq, Int.cast_zero, Int.cast_pow, Int.cast_ofNat, abs_zero,
        zero_add, sq_abs, ha] at hC
      rw [sq, mul_assoc, ← mul_pow] at hC
      norm_num at hC
      exact hk.not_ge hC
