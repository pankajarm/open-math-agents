import OMAStatements.S_mo_344423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344423.main := by
  intro n hn p γ hp hγ
  constructor
  · rintro ⟨lo, up, hlo, hle, h⟩
    by_contra hne
    have he : p - 2 + γ ≠ 0 := by intro h'; apply hne; linarith
    set e := p - 2 + γ with he_def
    set M : ℝ := up / (p - 1) + 1 with hM
    have hp1 : 0 < p - 1 := by linarith
    have hup : 0 < up := lt_of_lt_of_le hlo hle
    have hMpos : 0 < M := by rw [hM]; positivity
    set t : ℝ := M ^ e⁻¹ with ht
    have htpos : 0 < t := Real.rpow_pos_of_pos hMpos _
    have hte : t ^ e = M := Real.rpow_inv_rpow hMpos.le he
    let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    let y : EuclideanSpace ℝ (Fin n) := t • v
    have hy : ‖y‖ = t := by simp [y, norm_smul, hv, abs_of_pos htpos]
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hy; linarith
    have h2 := (h y hy0 y).2
    unfold OMA.S_mo_344423.weightedForm at h2
    rw [real_inner_self_eq_norm_sq, hy, hte] at h2
    have ht2 : 0 < t ^ 2 := by positivity
    have : t ^ 2 / t = t := by field_simp
    rw [this] at h2
    have key : M * (p - 1) * t ^ 2 ≤ up * t ^ 2 := by nlinarith
    have key2 : M * (p - 1) ≤ up := le_of_mul_le_mul_right key ht2
    rw [hM] at key2
    have : (up / (p - 1) + 1) * (p - 1) = up + (p - 1) := by field_simp
    linarith
  · intro hg
    have he : p - 2 + γ = 0 := by rw [hg]; ring
    refine ⟨1, p - 1, one_pos, by linarith, fun y hy z => ?_⟩
    unfold OMA.S_mo_344423.weightedForm
    rw [he, Real.rpow_zero, one_mul]
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have cs : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
    have hsq : (inner ℝ y z / ‖y‖) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have : (inner ℝ y z) ^ 2 ≤ (‖y‖ * ‖z‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) cs 2
      nlinarith
    have hp2 : 0 ≤ p - 2 := by linarith
    have h0 : 0 ≤ (inner ℝ y z / ‖y‖) ^ 2 := sq_nonneg _
    constructor <;> nlinarith
