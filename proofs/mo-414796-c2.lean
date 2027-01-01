import OMAStatements.S_mo_414796_c2
import Mathlib.Tactic.Ring

private theorem gap (r s n : Nat) (hs : 0 < s) (hn : 2 ≤ n) (h : s < r) :
    s^n + 2 ≤ r^n := by
  have hsq : s^2+2 ≤ r^2 := by
    calc
      s^2+2 ≤ s^2+2*s+1 := by omega
      _ = (s+1)^2 := by ring
      _ ≤ r^2 := Nat.pow_le_pow_left h _
  have hpos : 1 ≤ s^(n-2) := Nat.pow_pos hs
  calc
    s^n+2 = s^2*s^(n-2)+2 := by rw [← Nat.pow_add,show 2+(n-2) = n by omega]
    _ ≤ s^2*s^(n-2)+2*s^(n-2) := by omega
    _ = (s^2+2)*s^(n-2) := by ring
    _ ≤ r^2*r^(n-2) := Nat.mul_le_mul hsq (Nat.pow_le_pow_left (Nat.le_of_lt h) _)
    _ = r^n := by rw [← Nat.pow_add,show 2+(n-2) = n by omega]

private theorem factorBound (a u t : Nat) (ha : 0 < a) (hu : 0 < u) (ht : 0 < t)
    (h : a=1 → u=1 → t=1 → False) : 2 ≤ a*(u*t) := by
  have h₁ := Nat.mul_le_mul_left a (show 1 ≤ u*t from Nat.mul_pos hu ht)
  have h₂ := Nat.mul_le_mul_right (u*t) (show 1 ≤ a from ha)
  have h₃ := Nat.mul_le_mul_left u (show 1 ≤ t from ht)
  have h₄ := Nat.mul_le_mul_right t (show 1 ≤ u from hu)
  simp only [Nat.mul_one,Nat.one_mul] at h₁ h₂ h₃ h₄
  apply Nat.le_of_not_lt
  intro he
  exact h (by omega) (by omega) (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_414796_c2.main := by
  intro n r s t u a hn hr hs ht hu ha he
  have hb : 2 ≤ a*(u*t) := by
    apply factorBound a u t ha hu ht
    rintro rfl rfl rfl
    simp only [Nat.one_mul] at he
    have hsr : s < r := Nat.lt_of_not_ge (fun h =>
      Nat.not_le_of_gt (show s^n < r^n by omega) (Nat.pow_le_pow_left h _))
    have := gap r s n hs hn hsr
    omega
  have hD : a*r*s*t*u = a*(u*t)*(r*s) := by ring
  rw [hD]
  constructor
  · have h₁ := Nat.mul_le_mul_left (a*(u*t)) (show 1 ≤ r*s from Nat.mul_pos hr hs)
    rw [Nat.mul_one] at h₁
    omega
  · have hlow : 1 ≤ t*s^n := Nat.mul_pos ht (Nat.pow_pos hs)
    have hgap : u*r^n ≤ (a+1)*(t*s^n) := by
      have hw := Nat.mul_le_mul_left a hlow
      rw [Nat.mul_one] at hw
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hk : (a+1)*(u*t) ≤ (a*(u*t))^n := by
      calc
        (a+1)*(u*t) ≤ (a*(a*(u*t)))*(u*t) := by
          apply Nat.mul_le_mul_right
          have hw := Nat.mul_le_mul_left a hb
          omega
        _ = (a*(u*t))^2 := by ring
        _ ≤ (a*(u*t))^n := Nat.pow_le_pow_right (by omega) hn
    calc
      (u*r^n)^2 = u*r^n*(u*r^n) := by ring
      _ ≤ (a+1)*(t*s^n)*(u*r^n) := Nat.mul_le_mul_right _ hgap
      _ = (a+1)*(u*t)*(r*s)^n := by rw [Nat.mul_pow r s]; ring
      _ ≤ (a*(u*t))^n*(r*s)^n := Nat.mul_le_mul_right _ hk
      _ = (a*(u*t)*(r*s))^n := (Nat.mul_pow _ _ _).symm
