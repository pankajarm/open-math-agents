import OMAStatements.S_oeis_a016813_c2
import Mathlib.Init

open OMA.S_oeis_a016813_c2

private theorem firstStep (a : Nat) : step (4*a+1) = 3*a+1 := by
  unfold step
  omega

private theorem classify (m r : Nat) : blocks (m+1) r ↔ 4^r ∣ m := by
  induction r generalizing m with
  | zero => simp [blocks]
  | succ r ih =>
    rw [blocks]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hm : 4 ∣ m := by omega
      obtain ⟨a,rfl⟩ := hm
      rw [firstStep,ih] at h₂
      have co : Nat.Coprime (4^r) 3 := Nat.Coprime.pow_left r (by decide)
      obtain ⟨b,hb⟩ := co.dvd_of_dvd_mul_left h₂
      exact ⟨b,by rw [hb,Nat.pow_succ,Nat.mul_comm (4^r) 4,Nat.mul_assoc]⟩
    · rintro ⟨a,rfl⟩
      rw [Nat.pow_succ,Nat.mul_comm (4^r),Nat.mul_assoc,firstStep,ih]
      exact ⟨by omega,⟨3*a,Nat.mul_left_comm _ _ _⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a016813_c2.main := by
  refine ⟨classify,?_,?_⟩
  · intro r t
    induction r generalizing t with
    | zero => simp [run]
    | succ r ih =>
      rw [Nat.pow_succ,Nat.mul_comm (4^r),Nat.mul_assoc,run,firstStep,
        Nat.mul_left_comm 3 (4^r),ih,Nat.pow_succ,Nat.mul_assoc]
  · intro r t
    rw [classify,classify,Nat.pow_succ]
    constructor
    · rintro ⟨_,hn⟩ ⟨a,ha⟩
      exact hn ⟨a,by rw [ha,Nat.mul_assoc]⟩
    · intro hn
      refine ⟨⟨t,rfl⟩,?_⟩
      rintro ⟨a,ha⟩
      rw [Nat.mul_assoc] at ha
      exact hn ⟨a,Nat.mul_left_cancel (Nat.pow_pos (by decide)) ha⟩
