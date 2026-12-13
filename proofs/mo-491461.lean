import OMAStatements.S_mo_491461
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_491461

theorem x201_tors_mem {A : Type} [AddCommGroup A] (n : ℕ) (a : A) :
    a ∈ torsionSubgroup A n ↔ n • a = 0 := Iff.rfl

theorem x201_tors_le {A : Type} [AddCommGroup A] (m n : ℕ) :
    torsionSubgroup A m ≤ torsionSubgroup A (m * n) := by
  intro a ha
  rw [x201_tors_mem] at ha ⊢
  rw [mul_comm, ← smul_smul, ha, smul_zero]

theorem x201_tors_solution :
    ∀ (A : Type) [AddCommGroup A] (m n : ℕ),
      Nat.Coprime m n →
        torsionSubgroup A m ⊓ torsionSubgroup A n = ⊥ ∧
        torsionSubgroup A m ⊔ torsionSubgroup A n = torsionSubgroup A (m * n) := by
  intro A _ m n h
  have hg : ((Nat.gcd m n : ℕ) : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
    Nat.gcd_eq_gcd_ab m n
  rw [h] at hg
  have key : ∀ a : A, a = ((n : ℤ) * Nat.gcdB m n) • a + ((m : ℤ) * Nat.gcdA m n) • a := by
    intro a
    rw [← add_smul, add_comm, ← hg, Nat.cast_one, one_smul]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro a ha
    rw [AddSubgroup.mem_inf, x201_tors_mem, x201_tors_mem] at ha
    rw [AddSubgroup.mem_bot, key a, mul_comm, mul_smul, mul_comm (m : ℤ), mul_smul,
      natCast_zsmul, natCast_zsmul, ha.1, ha.2, smul_zero, smul_zero, add_zero]
  · apply le_antisymm
    · exact sup_le (x201_tors_le m n) (by rw [mul_comm]; exact x201_tors_le n m)
    · intro a ha
      rw [x201_tors_mem] at ha
      rw [key a]
      apply AddSubgroup.add_mem_sup
      · rw [x201_tors_mem, ← natCast_zsmul, smul_smul, mul_left_comm, ← mul_assoc,
          mul_smul, ← Nat.cast_mul, natCast_zsmul, smul_comm, mul_comm n m, ha, smul_zero]
      · rw [x201_tors_mem, ← natCast_zsmul, smul_smul, ← mul_assoc, mul_comm (n : ℤ),
          mul_smul, ← Nat.cast_mul, natCast_zsmul, smul_comm, ha, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_491461.main := x201_tors_solution
