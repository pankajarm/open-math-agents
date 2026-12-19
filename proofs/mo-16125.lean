import OMAStatements.S_mo_16125
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_16125 in
theorem count_ge_one_16125 (s : Finset ℝ) (w : ℝ) (k : ℤ) (hk : k ∈ s.image (bin w)) :
    1 ≤ count s w k := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
  unfold count
  have : (s.filter (fun y => bin w y = bin w x)).Nonempty := ⟨x, by simp [hx]⟩
  exact_mod_cast this.card_pos

open OMA.S_mo_16125 in
theorem count_sum_16125 (s : Finset ℝ) (w : ℝ) :
    ∑ k ∈ s.image (bin w), count s w k = (s.card : ℝ) := by
  unfold count
  rw [← Nat.cast_sum]
  congr 1
  exact (Finset.card_eq_sum_card_image (bin w) s).symm

theorem OMA.solution : type_of% @OMA.S_mo_16125.main := by
  intro s hs w _hw
  simp only
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum := count_sum_16125 s w
  have hge := count_ge_one_16125 s w
  have key : -(∑ k ∈ s.image (OMA.S_mo_16125.bin w),
      (OMA.S_mo_16125.count s w k / s.card) * Real.log (OMA.S_mo_16125.count s w k / s.card))
      = Real.log s.card - (∑ k ∈ s.image (OMA.S_mo_16125.bin w),
        OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k)) / s.card := by
    have : ∀ k ∈ s.image (OMA.S_mo_16125.bin w),
        (OMA.S_mo_16125.count s w k / s.card) * Real.log (OMA.S_mo_16125.count s w k / s.card)
        = OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k) / s.card
          - OMA.S_mo_16125.count s w k / s.card * Real.log s.card := by
      intro k hk
      have h1 := hge k hk
      rw [Real.log_div (by linarith) hn.ne']
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      ← Finset.sum_div, hsum, div_self hn.ne']
    ring
  refine ⟨key, ?_, ?_⟩
  · rw [neg_nonneg]
    apply Finset.sum_nonpos
    intro k hk
    have h1 := hge k hk
    have hle : OMA.S_mo_16125.count s w k ≤ s.card := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j hj => by linarith [hge j hj]) hk
    apply mul_nonpos_of_nonneg_of_nonpos
    · positivity
    · apply Real.log_nonpos (by positivity)
      rw [div_le_one hn]; exact hle
  · rw [key]
    have : 0 ≤ (∑ k ∈ s.image (OMA.S_mo_16125.bin w),
        OMA.S_mo_16125.count s w k * Real.log (OMA.S_mo_16125.count s w k)) / s.card := by
      apply div_nonneg _ hn.le
      apply Finset.sum_nonneg
      intro k hk
      have h1 := hge k hk
      exact mul_nonneg (by linarith) (Real.log_nonneg h1)
    linarith
