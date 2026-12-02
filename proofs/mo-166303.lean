import OMAStatements.S_mo_166303
import Mathlib

namespace OMA.S_mo_166303.Pf

theorem cov_eq (n a b S Ta Tb : ℕ)
    (hS : (∑ w : Fin n → Bool, occ a w * occ b w) = S)
    (ha : (∑ w : Fin n → Bool, occ a w) = Ta)
    (hb : (∑ w : Fin n → Bool, occ b w) = Tb) :
    cov n a b = (S : ℚ) / 2 ^ n - ((Ta : ℚ) / 2 ^ n) * ((Tb : ℚ) / 2 ^ n) := by
  unfold cov
  rw [← hS, ← ha, ← hb]
  push_cast
  rfl

end OMA.S_mo_166303.Pf

open OMA.S_mo_166303 OMA.S_mo_166303.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_166303.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cov_eq 2 2 2 2 2 2 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 3 2 2 12 8 8 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 3 2 3 4 8 2 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 3 3 2 4 2 8 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 3 3 3 2 2 2 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 2 2 64 28 28 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 2 3 24 28 8 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 2 4 8 28 2 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 3 2 24 8 28 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 3 3 12 8 8 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 3 4 4 8 2 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 4 2 8 2 28 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 4 3 4 2 8 (by decide) (by decide) (by decide)]; norm_num
  · rw [cov_eq 4 4 4 2 2 2 (by decide) (by decide) (by decide)]; norm_num
