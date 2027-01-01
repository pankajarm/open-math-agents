import OMAStatements.S_oeis_a214280_c2
import Mathlib.Init

open OMA.S_oeis_a214280_c2

private theorem nonzero (p : Nat) (hp : prime p) (h : 3 < p) : p%3 ≠ 0 := by
  intro hz
  have := hp.2 3 (Nat.dvd_of_mod_eq_zero hz)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a214280_c2.main := by
  intro p hp h
  have formula (n y : Nat) (hy : chain p n y) :
      3 < y ∧ ((p%3 = 1 ∧ y%3 = 1 ∧ y = 2^n*(p-1)+1) ∨
      (p%3 = 2 ∧ y%3 = 2 ∧ y+1 = 2^n*(p+1))) := by
    induction hy with
    | start =>
      have hn := nonzero _ hp h
      have hl := Nat.mod_lt p (show 0 < 3 by decide)
      have hm : p%3 = 1 ∨ p%3 = 2 := by omega
      refine ⟨h,?_⟩
      simp only [Nat.pow_zero,Nat.one_mul]
      rcases hm with he|he
      · exact Or.inl ⟨he,he,by omega⟩
      · exact Or.inr ⟨he,he,by simp⟩
    | @step n x y _ hprime he ih =>
      have hl : 3 < y := by omega
      have hn := nonzero _ hprime hl
      refine ⟨hl,?_⟩
      rcases ih.2 with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
      · left
        rw [Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc]
        omega
      · right
        rw [Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc]
        omega
  refine ⟨fun n y hy => (formula n y hy).2,?_⟩
  intro n x y hx hy
  have h₁ := (formula n x hx).2
  have h₂ := (formula n y hy).2
  omega
