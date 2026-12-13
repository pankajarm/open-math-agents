import OMAStatements.S_mo_473419
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_473419

theorem ks_eq' (x : ℤ) : koszulSign x = if Even x then 1 else -1 := by
  unfold koszulSign
  simp [Int.even_iff]

theorem ks_one' : koszulSign 1 = -1 := by decide

end OMA.S_mo_473419

open OMA.S_mo_473419 in
theorem OMA.solution : type_of% @OMA.S_mo_473419.main := by
  intro k A _ _ _ h2 P d hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n a b
    unfold gradedComm
    simp only [ks_eq']
    rcases em (Even m) with hm | hm <;> rcases em (Even n) with hn | hn <;>
      simp [Int.even_mul, hm, hn, mul_comm n m] <;>
      first | noncomm_ring | abel
  · intro m n p a b c
    unfold gradedComm
    simp only [ks_eq']
    rcases em (Even m) with hm | hm <;> rcases em (Even n) with hn | hn <;>
      rcases em (Even p) with hp | hp <;>
      simp [Int.even_mul, Int.even_add, hm, hn, hp] <;>
      first | noncomm_ring | abel
  · intro m n a b ha hb
    unfold gradedComm
    have hab := hL m a b ha
    have hba := hL n b a hb
    have e : ∀ (s : ℤ) (x : A), d ((s : A) * x) = s • d x := by
      intro s x; rw [← zsmul_eq_mul, map_zsmul]
    rw [map_sub, hab, e, hba]
    simp only [ks_eq']
    rcases em (Even m) with hm | hm <;> rcases em (Even n) with hn | hn <;>
      simp [Int.even_mul, hm, hn, ← Int.not_even_iff_odd] <;>
      first | noncomm_ring | abel
  · intro ξ
    have h1 : gradedComm 1 1 ξ ξ = (2 : A) * (ξ * ξ) := by
      unfold gradedComm
      rw [mul_one, ks_one']
      push_cast
      noncomm_ring
    refine ⟨h1, ?_⟩
    rw [h1]
    have : (2 : k)⁻¹ • ((2 : A) * (ξ * ξ)) = ξ * ξ := by
      rw [show (2 : A) * (ξ * ξ) = (2 : k) • (ξ * ξ) by rw [two_smul, two_mul], smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    rw [this]
