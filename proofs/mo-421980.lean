import OMAStatements.S_mo_421980
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_421980

theorem comm_iff' {R : Type} [Ring R] [StarRing R] (p q : R) (hp : IsProj p) (hq : IsProj q) :
    (p * q = p ↔ q * p = p) := by
  constructor
  · intro h
    have := congrArg star h
    rwa [star_mul, hp.2, hq.2] at this
  · intro h
    have := congrArg star h
    rwa [star_mul, hp.2, hq.2] at this

theorem sol_aux (R : Type) [Ring R] [StarRing R] :
      (∀ p q : R, IsProj p → IsProj q → (p * q = p ↔ q * p = p)) ∧
      (∀ p : R, IsProj p → projLe p p) ∧
      (∀ p q : R, IsProj p → IsProj q → projLe p q → projLe q p → p = q) ∧
      (∀ p q r : R, projLe p q → projLe q r → projLe p r) ∧
      (IsProj (0 : R) ∧ IsProj (1 : R) ∧
        ∀ p : R, IsProj p → projLe 0 p ∧ projLe p 1) ∧
      (∀ p : R, IsProj p → IsProj (1 - p) ∧ 1 - (1 - p) = p) ∧
      (∀ p q : R, IsProj p → IsProj q → projLe p q → projLe (1 - q) (1 - p)) ∧
      (∀ p q : R, IsProj p → IsProj q → p * q = 0 →
        q * p = 0 ∧ IsProj (p + q) ∧ projLe p (p + q) ∧ projLe q (p + q) ∧
        ∀ r : R, IsProj r → projLe p r → projLe q r → projLe (p + q) r) := by
  refine ⟨comm_iff', fun p hp => hp.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hq h1 h2
    unfold projLe at h1 h2
    have h3 : q * p = p := (comm_iff' p q hp hq).1 h1
    rw [← h3, h2]
  · intro p q r h1 h2
    unfold projLe at *
    rw [← h1, mul_assoc, h2]
  · refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun p hp => ⟨by simp [projLe], by simp [projLe]⟩⟩
  · intro p hp
    refine ⟨⟨?_, ?_⟩, by abel⟩
    · rw [sub_mul, mul_sub, mul_sub, hp.1]; simp
    · rw [star_sub, star_one, hp.2]
  · intro p q hp hq h
    unfold projLe at *
    have h3 : q * p = p := (comm_iff' p q hp hq).1 h
    rw [sub_mul, mul_sub, mul_sub, h3]; simp
  · intro p q hp hq h
    have h0 : q * p = 0 := by
      have := congrArg star h
      rwa [star_mul, hp.2, hq.2, star_zero] at this
    refine ⟨h0, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [add_mul, mul_add, mul_add, hp.1, hq.1, h, h0]; simp
    · rw [star_add, hp.2, hq.2]
    · show p * (p + q) = p
      rw [mul_add, hp.1, h, add_zero]
    · show q * (p + q) = q
      rw [mul_add, hq.1, h0, zero_add]
    · intro r hr h1 h2
      show (p + q) * r = p + q
      unfold projLe at h1 h2
      rw [add_mul, h1, h2]

end OMA.S_mo_421980

theorem OMA.solution : type_of% @OMA.S_mo_421980.main :=
  fun R _ _ => OMA.S_mo_421980.sol_aux R
