import OMAStatements.S_oeis_a147799_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a147799_c2

private theorem support (p x k : Nat) (hp : p.Prime) :
    p ∣ scan x k ↔ p ≤ k ∧ p ∣ x := by
  induction k with
  | zero =>
    have := hp.pos
    rw [scan]
    exact iff_of_false hp.not_dvd_one (by omega)
  | succ k ih =>
    rw [scan]
    split
    next h =>
        rw [hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp h.1,ih]
        constructor
        · rintro (he|hh)
          · subst p
            exact ⟨Nat.le_refl _,h.2⟩
          · exact ⟨by omega,hh.2⟩
        · intro hh
          by_cases he : p = k+1
          · exact Or.inl he
          · exact Or.inr ⟨by omega,hh.2⟩
    next h =>
        rw [ih]
        constructor
        · intro hh
          exact ⟨by omega,hh.2⟩
        · intro hh
          have he : p ≠ k+1 := by
            intro e
            subst p
            exact h ⟨hp,hh.2⟩
          exact ⟨by omega,hh.2⟩

private theorem kernel (p x : Nat) (hp : p.Prime) (hx : 0 < x) :
    p ∣ scan x x ↔ p ∣ x := by
  rw [support p x x hp]
  exact ⟨And.right,fun h => ⟨Nat.le_of_dvd hx h,h⟩⟩

private theorem smallest (P : Nat → Prop) (r : Nat) (h : P r) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hh : ∃ b, P b ∧ b < r
    · obtain ⟨b,hb,hl⟩ := hh
      exact ih b hl hb
    · exact ⟨r,h,fun b hb => Nat.le_of_not_gt (fun hl => hh ⟨b,hb,hl⟩)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a147799_c2.main := by
  intro n hn
  have hpow (j : Nat) : (7^j)%2 = 1 ∧ (7^j)%3 = 1 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ,Nat.mul_mod,Nat.mul_mod (7^j) 7 3,ih.1,ih.2]
      decide
  have hh := hpow n
  have all (m : Nat) (hm : candidate n m) :
      2 ∣ score n m ∧ (3 ∣ score n m ↔ m%3 = 0 ∨ m%3 = 1) := by
    have hx := Nat.mul_pos hm.1 (Nat.sub_pos_of_lt hm.2.1)
    have hl := hm.2.1
    unfold score
    rw [kernel _ _ Nat.prime_two hx,kernel _ _ Nat.prime_three hx,
      Nat.prime_two.dvd_mul,Nat.prime_three.dvd_mul]
    omega
  refine ⟨?_,all⟩
  have hl : 1 < 7^n := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_succ]
      have hpos : 0 < 7^n := Nat.pow_pos (by decide)
      omega
  have h1 : attained n (score n 1) := ⟨1,⟨by decide,hl,by decide⟩,rfl⟩
  obtain ⟨r,hr,hmin⟩ := smallest (attained n) _ h1
  refine ⟨r,hr,?_,hmin⟩
  obtain ⟨m,hm,rfl⟩ := hr
  exact (all m hm).1
