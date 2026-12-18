import OMAStatements.S_mo_223752
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_223752 in
theorem OMA.solution : type_of% @OMA.S_mo_223752.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, by decide, ?_, by decide, by decide, ?_, ?_,
    ⟨rfl, by decide⟩⟩
  · intro a b c d p q r s h
    unfold tameExp
    linear_combination (b * c - a * d) * h
  · intro m c d
    simp [TameRamified, tameExp]
  · intro m a b
    simp [TameRamified, tameExp]
  · intro m p q r s hm h
    unfold TameRamified
    have e : tameExp 1 0 0 1 p q r s = -1 := by
      unfold tameExp; linear_combination (-1 : ℤ) * h
    rw [e]
    intro hd
    have : (Int.ofNat m) ∣ 1 := by simpa using hd
    have h1 : ((m : ℤ)) ∣ 1 := this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega
  · intro m a b c d p q r s h hd
    unfold TameRamified
    have e : tameExp a b c d p q r s = -(a * d - b * c) := by
      unfold tameExp; linear_combination (b * c - a * d) * h
    rw [e, Int.dvd_neg]
    exact not_not.2 hd
  · rintro ⟨x, y, z, l, c⟩ h
    simp only [RatFun5.deg, cremonaPullbackFun] at h ⊢
    refine ⟨by linear_combination 2 * h, ?_⟩
    simp only [RatFun5.mk.injEq, and_true]
    refine ⟨by linear_combination h, by linear_combination h, by linear_combination h⟩
  all_goals intro D; cases D <;> decide
