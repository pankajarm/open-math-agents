import OMAStatements.S_mo_382443
import Mathlib

namespace OMA.W3005.A

open MeasureTheory
open scoped ENNReal BigOperators
open OMA.S_mo_382443

noncomputable def lo (k : ℕ) (c : Coordinates k) (r : ℝ) : Coordinates k :=
  Sum.elim (fun i => max 0 (c (Sum.inl i) - r)) (fun i => c (Sum.inr i) - r)

noncomputable def hi (k : ℕ) (c : Coordinates k) (r : ℝ) : Coordinates k :=
  fun j => c j + r

theorem ball_sub (k : ℕ) (center : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    ball k center r ⊆ Set.Icc (lo k center.val r) (hi k center.val r) := by
  intro x hx
  obtain ⟨hxd, hxn⟩ := hx
  rw [pi_norm_le_iff_of_nonneg hr.le] at hxn
  constructor
  · intro j
    have := hxn j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at this
    cases j with
    | inl i =>
      simp only [lo, Sum.elim_inl]
      exact max_le (hxd i).1 (by linarith)
    | inr i =>
      simp only [lo, Sum.elim_inr]
      linarith
  · intro j
    have := hxn j
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at this
    simp only [hi]
    linarith

theorem box_sub (k : ℕ) (center : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    Set.Icc (lo k center.val r) (hi k center.val r) ⊆
      ball k center r ∪ ⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0} := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  by_cases h : ∃ i : Fin k, x (Sum.inl i) = 0 ∧ x (Sum.inr i) < 0
  · obtain ⟨i, hi0, -⟩ := h
    exact Or.inr (Set.mem_iUnion.2 ⟨i, hi0⟩)
  · simp only [not_exists, not_and, not_lt] at h
    left
    refine ⟨fun i => ⟨?_, fun h0 => h i h0⟩, ?_⟩
    · have := h1 (Sum.inl i)
      simp only [lo, Sum.elim_inl] at this
      exact le_trans (le_max_left _ _) this
    · rw [pi_norm_le_iff_of_nonneg hr.le]
      intro j
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have a1 := h1 j
      have a2 := h2 j
      simp only [hi] at a2
      cases j with
      | inl i =>
        simp only [lo, Sum.elim_inl] at a1
        have := le_max_right 0 (center.val (Sum.inl i) - r)
        constructor <;> linarith
      | inr i =>
        simp only [lo, Sum.elim_inr] at a1
        constructor <;> linarith

theorem null_set (k : ℕ) :
    volume (⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0}) = 0 := by
  rw [measure_iUnion_null_iff]
  intro i
  rw [volume_pi]
  exact Measure.pi_hyperplane _ (Sum.inl i) 0

theorem vol_ball (k : ℕ) (center : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    volume (ball k center r) =
      ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i))) := by
  have e1 : volume (ball k center r) = volume (Set.Icc (lo k center.val r) (hi k center.val r)) := by
    apply le_antisymm (measure_mono (ball_sub k center r hr))
    calc volume (Set.Icc (lo k center.val r) (hi k center.val r))
        ≤ volume (ball k center r ∪ ⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0}) :=
          measure_mono (box_sub k center r hr)
      _ ≤ volume (ball k center r) + volume (⋃ i : Fin k, {x : Coordinates k | x (Sum.inl i) = 0}) :=
          measure_union_le _ _
      _ = volume (ball k center r) := by rw [null_set, add_zero]
  rw [e1, Real.volume_Icc_pi, Fintype.prod_sum_type, mul_comm]
  congr 1
  · have h2 : ∀ a : Fin k, ENNReal.ofReal (hi k center.val r (Sum.inr a) -
        lo k center.val r (Sum.inr a)) = ENNReal.ofReal (2 * r) := by
      intro a
      simp only [hi, lo, Sum.elim_inr]
      congr 1
      ring
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · apply Finset.prod_congr rfl
    intro i _
    simp only [hi, lo, Sum.elim_inl]
    congr 1
    have hc := (center.2 i).1
    rcases le_total r (center.val (Sum.inl i)) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring

theorem aux : ∀ (k : ℕ) (scale : ℝ≥0∞) (center : coordinateDomain k) (r : ℝ),
    0 < scale → scale < ⊤ → 0 < r →
    (thurstonMeasure k scale (ball k center r) =
      scale * ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i)))) ∧
    (thurstonMeasure k scale (ball k center r) =
      thurstonMeasure k scale (ball k (zeroCenter k) 1) * ENNReal.ofReal r ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i)))) := by
  intro k scale center r _ _ hr
  have key : ∀ (c : coordinateDomain k) (s : ℝ), 0 < s →
      thurstonMeasure k scale (ball k c s) =
        scale * (ENNReal.ofReal (2 * s) ^ k *
          ∏ i : Fin k, ENNReal.ofReal (s + min s (c.val (Sum.inl i)))) := by
    intro c s hs
    simp only [thurstonMeasure, Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_eq_self _ (fun x hx => hx.1), vol_ball k c s hs]
  refine ⟨by rw [key center r hr, mul_assoc], ?_⟩
  rw [key center r hr, key (zeroCenter k) 1 one_pos]
  have h0 : ∏ i : Fin k, ENNReal.ofReal (1 + min 1 ((zeroCenter k).val (Sum.inl i))) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp [zeroCenter]
  rw [h0, mul_one, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), mul_pow, mul_one]
  ring

end OMA.W3005.A

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := OMA.W3005.A.aux
