import OMAStatements.S_oeis_a187467_c2
import Mathlib.Init

open OMA.S_oeis_a187467_c2

private def divisor (p : Nat) : Nat :=
  if p = 19 then 317 else if p = 7 then 11 else if p = 3 ∨ p = 13 then 5 else 3

private theorem checks : ∀ p : Fin 31, 2 < p.val → prime p.val →
    2 ≤ divisor p.val ∧ divisor p.val ≤ 317 ∧
    (p.val*2^13) % divisor p.val = 1 ∧ 2^1580 % divisor p.val = 1 := by
  decide +kernel

private theorem persists (p d m : Nat) (hp : (p*2^13)%d = 1) (hd : 2^1580%d = 1) :
    (p*2^(13+1580*m))%d = 1 := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, ← Nat.mul_assoc,
      Nat.mul_mod, ih, hd, Nat.one_mul]
    exact (show 1%d = 1 by
      have h := Nat.mod_mod (2^1580) d
      rw [hd] at h
      exact h)

private theorem lastPrime : prime 253951 := by
  have check : ∀ i : Fin 504, 2 ≤ i.val → 253951%i.val ≠ 0 := by decide +kernel
  refine ⟨by decide,?_⟩
  intro d hd h
  by_cases ht : d.val < 504
  · exact check ⟨d.val,ht⟩ hd h
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero h
  have hp : u < 504 := by
    apply Nat.lt_of_not_ge
    intro ha
    have := Nat.mul_le_mul (show 504 ≤ d.val by omega) ha
    omega
  have hq : 2 ≤ u := by
    by_cases hz : u = 0
    · rw [hz,Nat.mul_zero] at hu
      omega
    by_cases ho : u = 1
    · rw [ho,Nat.mul_one] at hu
      omega
    omega
  exact check ⟨u,hp⟩ hq (Nat.mod_eq_zero_of_dvd ⟨d.val,hu.trans (Nat.mul_comm _ _)⟩)

theorem OMA.solution : type_of% @OMA.S_oeis_a187467_c2.main := by
  refine ⟨?_,⟨by decide,by decide +kernel,lastPrime⟩,by decide +kernel⟩
  rintro m p ⟨hp,h,hprime⟩
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨h₁,h₂,h₃,h₄⟩ := checks ⟨p,hlt⟩ hp h
  let d := divisor p
  let z := p*2^(13+1580*m)
  have he : z%d = 1 := persists _ _ m h₃ h₄
  have hb : 24576 ≤ z := Nat.mul_le_mul (show 3 ≤ p from hp)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 13 ≤ 13+1580*m))
  have hd : d < z-1 := by
    change d ≤ 317 at h₂
    omega
  have hs : z-1 = d*(z/d) := by
    have := Nat.mod_add_div z d
    omega
  exact hprime.2 ⟨d,hd⟩ h₁ (Nat.mod_eq_zero_of_dvd ⟨z/d,hs⟩)
