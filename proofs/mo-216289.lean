import OMAStatements.S_mo_216289
import Mathlib
-- Credit: @pankajarm

namespace OMA.P_mo_216289

open OMA.S_mo_216289

lemma root_mul (p n : ℕ) : root (p * n) = root p * root n := by
  unfold root
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast
  ring

lemma root_self (n : ℕ) : root n * root n = (n : ℂ) := by
  unfold root
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  ring

lemma root_zero : root 0 = 0 := by
  unfold root
  simp

lemma key (p : ℕ) (u : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    hecke p ((p : ℂ) * u) (half a) n = root p * half (hecke p u a) n := by
  simp only [hecke, half]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [root_zero]
  · by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [if_pos (dvd_mul_right p m), if_pos (dvd_mul_right p m),
        Nat.mul_div_cancel_left m hp, root_mul, root_mul]
      have := root_self p
      linear_combination (u * root m * a m) * (-this)
    · rw [if_neg hd, if_neg hd, root_mul]
      ring

end OMA.P_mo_216289

open OMA.S_mo_216289 OMA.P_mo_216289 in
theorem OMA.solution : type_of% @OMA.S_mo_216289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n
    unfold half
    rw [← mul_assoc, root_self]
  · intro p hp u v
    constructor
    · intro h
      have h1 := h (fun _ => 1) p
      simp only [hecke, half, if_pos (dvd_refl p), Nat.div_self hp, root_mul] at h1
      have r1 : root 1 = 1 := by unfold root; simp
      rw [r1] at h1
      have := root_self p
      linear_combination h1 + u * this
    · rintro rfl a n
      exact key p u a n
  · intro p k χ lam a h n
    have e : χ * (p : ℂ) ^ (k + 1) = (p : ℂ) * (χ * (p : ℂ) ^ k) := by ring
    rw [e, key, mul_assoc]
    congr 1
    unfold half
    rw [h n]
    ring
