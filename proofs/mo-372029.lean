import OMAStatements.S_mo_372029
import Mathlib

theorem OMA.W2686.rw1 {N : ℕ} (w : Fin N → ℝ) (hw : ∀ k, 0 < w k) (s : ℝ) (c : Fin N → ℝ) :
    OMA.S_mo_372029.homSobolevNorm w s c = Real.sqrt (∑ k, (w k ^ s * c k) ^ 2) := by
  unfold OMA.S_mo_372029.homSobolevNorm
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [two_mul, Real.rpow_add (hw k)]
  ring

theorem OMA.W2686.tri {N : ℕ} (u v : Fin N → ℝ) :
    Real.sqrt (∑ k, (u k + v k) ^ 2) ≤ Real.sqrt (∑ k, u k ^ 2) + Real.sqrt (∑ k, v k ^ 2) := by
  have hA : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ k, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u v
  rw [Real.sqrt_le_left (by positivity)]
  have e : ∑ k, (u k + v k) ^ 2 = ∑ k, u k ^ 2 + 2 * ∑ k, u k * v k + ∑ k, v k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_372029.main := by
  intro N w hw s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    unfold OMA.S_mo_372029.homSobolevNorm
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ w k ^ (2 * s) * c k ^ 2 := fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _)
    rw [Real.sqrt_eq_zero (Finset.sum_nonneg hnn), Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h
      funext k
      have := h k (Finset.mem_univ k)
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (Real.rpow_pos_of_pos (hw k) _).ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    · rintro rfl k _
      simp
  · intro a c
    unfold OMA.S_mo_372029.homSobolevNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro c d
    rw [OMA.W2686.rw1 w hw, OMA.W2686.rw1 w hw, OMA.W2686.rw1 w hw]
    have := OMA.W2686.tri (fun k => w k ^ s * c k) (fun k => w k ^ s * d k)
    simpa [mul_add] using this
  · intro s₁ s₂ c
    rw [OMA.W2686.rw1 w hw s₁, OMA.W2686.rw1 w hw s₂]
    unfold OMA.S_mo_372029.homSobolevNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hw k).le _) (sq_nonneg _))]
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => w k ^ s₁ * c k)
      (fun k => w k ^ s₂ * c k)
    refine le_trans (le_of_eq ?_) cs
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show 2 * ((s₁ + s₂) / 2) = s₁ + s₂ by ring, Real.rpow_add (hw k)]
    ring
