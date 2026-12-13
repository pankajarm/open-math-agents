import OMAStatements.S_mo_422715
import Mathlib
-- Credit: @pankajarm

open scoped Pointwise

namespace OMA.S_mo_422715.X

theorem elem_nonneg {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (F : ℂ → B) :
    ∀ r ∈ holderSet U α F, 0 ≤ r := by
  rintro r ⟨z, -, w, -, h0, -, rfl⟩
  exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem semi_nonneg {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (F : ℂ → B) :
    0 ≤ holderSeminorm U α F :=
  Real.sSup_nonneg (elem_nonneg U α F)

theorem subadd {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (F G : ℂ → B)
    (hF : BddAbove (holderSet U α F)) (hG : BddAbove (holderSet U α G)) :
    holderSeminorm U α (F + G) ≤ holderSeminorm U α F + holderSeminorm U α G := by
  rcases (holderSet U α (F + G)).eq_empty_or_nonempty with he | hne
  · unfold holderSeminorm
    rw [he, Real.sSup_empty]
    exact add_nonneg (semi_nonneg U α F) (semi_nonneg U α G)
  · unfold holderSeminorm
    apply csSup_le hne
    rintro r ⟨z, hz, w, hw, h0, h1, rfl⟩
    have hd : 0 < ‖z - w‖ ^ α := Real.rpow_pos_of_pos h0 _
    have mF : ‖F z - F w‖ / ‖z - w‖ ^ α ∈ holderSet U α F := ⟨z, hz, w, hw, h0, h1, rfl⟩
    have mG : ‖G z - G w‖ / ‖z - w‖ ^ α ∈ holderSet U α G := ⟨z, hz, w, hw, h0, h1, rfl⟩
    have e1 := le_csSup hF mF
    have e2 := le_csSup hG mG
    have : ‖(F + G) z - (F + G) w‖ / ‖z - w‖ ^ α ≤
        ‖F z - F w‖ / ‖z - w‖ ^ α + ‖G z - G w‖ / ‖z - w‖ ^ α := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hd.le
      have : (F + G) z - (F + G) w = (F z - F w) + (G z - G w) := by
        simp only [Pi.add_apply]; abel
      rw [this]; exact norm_add_le _ _
    linarith

theorem homog {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (U : Set ℂ) (α : ℝ)
    (c : ℝ) (F : ℂ → B) :
    holderSeminorm U α (c • F) = ‖c‖ * holderSeminorm U α F := by
  have hs : holderSet U α (c • F) = ‖c‖ • holderSet U α F := by
    ext r
    constructor
    · rintro ⟨z, hz, w, hw, h0, h1, rfl⟩
      refine ⟨‖F z - F w‖ / ‖z - w‖ ^ α, ⟨z, hz, w, hw, h0, h1, rfl⟩, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← smul_sub, norm_smul]
      ring
    · rintro ⟨y, ⟨z, hz, w, hw, h0, h1, rfl⟩, rfl⟩
      refine ⟨z, hz, w, hw, h0, h1, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← smul_sub, norm_smul]
      ring
  unfold holderSeminorm
  rw [hs, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul]

theorem near {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (F : ℂ → B)
    (hF : BddAbove (holderSet U α F)) (h0 : holderSeminorm U α F = 0)
    (z w : ℂ) (hz : z ∈ U) (hw : w ∈ U) (h1 : ‖z - w‖ < 1) : F z = F w := by
  rcases (norm_nonneg (z - w)).lt_or_eq with hp | hp
  · have m : ‖F z - F w‖ / ‖z - w‖ ^ α ∈ holderSet U α F := ⟨z, hz, w, hw, hp, h1, rfl⟩
    have e := le_csSup hF m
    unfold holderSeminorm at h0
    rw [h0] at e
    have hd : 0 < ‖z - w‖ ^ α := Real.rpow_pos_of_pos hp _
    have : ‖F z - F w‖ ≤ 0 := by
      have := (div_le_iff₀ hd).mp e
      linarith
    have : ‖F z - F w‖ = 0 := le_antisymm this (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · have : z - w = 0 := norm_eq_zero.mp hp.symm
    rw [sub_eq_zero.mp this]

theorem const {B : Type} [NormedAddCommGroup B] (U : Set ℂ) (α : ℝ) (hU : Convex ℝ U)
    (F : ℂ → B) (hF : BddAbove (holderSet U α F)) (h0 : holderSeminorm U α F = 0) :
    ∀ z ∈ U, ∀ w ∈ U, F z = F w := by
  intro z hz w hw
  obtain ⟨N, hN⟩ := exists_nat_gt ‖w - z‖
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (norm_nonneg _) hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  set pt : ℕ → ℂ := fun k => z + ((k : ℝ) / N) • (w - z) with hpt
  have mem : ∀ k, k ≤ N → pt k ∈ U := by
    intro k hk
    apply hU.add_smul_sub_mem hz hw
    constructor
    · positivity
    · rw [div_le_one hNpos]; exact_mod_cast hk
  have step : ∀ k, ‖pt (k + 1) - pt k‖ < 1 := by
    intro k
    have : pt (k + 1) - pt k = (1 / (N : ℝ)) • (w - z) := by
      simp only [hpt]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_lt_iff₀ hNpos, mul_one]
    exact hN
  have ind : ∀ k, k ≤ N → F (pt k) = F z := by
    intro k
    induction k with
    | zero => intro _; simp [hpt]
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      exact near U α F hF h0 _ _ (mem _ hk) (mem _ (by omega)) (step k)
  have hNw : pt N = w := by
    simp only [hpt]
    rw [div_self hN0, one_smul]
    abel
  rw [← hNw, ind N le_rfl]

end OMA.S_mo_422715.X

theorem OMA.solution : type_of% @OMA.S_mo_422715.main := by
  intro B _ _ U α hU _
  exact ⟨fun F G hF hG => OMA.S_mo_422715.X.subadd U α F G hF hG,
    fun c F _ => OMA.S_mo_422715.X.homog U α c F,
    fun F hF h0 => OMA.S_mo_422715.X.const U α hU F hF h0⟩
