import OMAStatements.S_mo_404537_c2
import Mathlib

namespace MO404537Aux

/-- number of solutions of `x ^ f = 1` in a finite cyclic group. -/
lemma card_pow_eq_one (G : Type) [CommGroup G] [IsCyclic G] [Finite G] (f : ℕ) :
    Nat.card {x : G // x ^ f = 1} = (Nat.card G).gcd f := by
  rw [← IsCyclic.card_powMonoidHom_ker G f]
  rfl

lemma gcd4 (a : ℕ) : Nat.gcd 4 a = Nat.gcd (a % 4) 4 := Nat.gcd_rec 4 a

lemma gcd2 (a : ℕ) : Nat.gcd 2 a = Nat.gcd (a % 2) 2 := Nat.gcd_rec 2 a

lemma pow_mod4_odd (q k : ℕ) : q ^ (2 * k + 1) % 4 = if q % 2 = 0 then (if k = 0 then q % 4 else 0)
    else q % 4 := by
  have h2 : ∀ r : ℕ, r < 4 → r ^ 2 % 4 = if r % 2 = 0 then 0 else 1 := by
    intro r hr; interval_cases r <;> simp
  have hq : q ^ 2 % 4 = if q % 2 = 0 then 0 else 1 := by
    rw [Nat.pow_mod, h2 _ (Nat.mod_lt _ (by norm_num))]
    have : q % 4 % 2 = q % 2 := Nat.mod_mod_of_dvd q (by norm_num)
    rw [this]
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hq]
  split_ifs with h hk
  · subst hk; simp
  · rw [zero_pow hk]; simp
  · simp

lemma pow_mod4_even (q k : ℕ) (hk : 0 < k) : q ^ (2 * k) % 4 = if q % 2 = 0 then 0 else 1 := by
  have h2 : ∀ r : ℕ, r < 4 → r ^ 2 % 4 = if r % 2 = 0 then 0 else 1 := by
    intro r hr; interval_cases r <;> simp
  have hq : q ^ 2 % 4 = if q % 2 = 0 then 0 else 1 := by
    rw [Nat.pow_mod, h2 _ (Nat.mod_lt _ (by norm_num))]
    have : q % 4 % 2 = q % 2 := Nat.mod_mod_of_dvd q (by norm_num)
    rw [this]
  rw [pow_mul, Nat.pow_mod, hq]
  split_ifs
  · rw [zero_pow hk.ne']; rfl
  · simp

end MO404537Aux

open MO404537Aux in
theorem OMA.solution : type_of% @OMA.S_mo_404537_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ f
    classical
    rw [card_pow_eq_one, Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_comm]
  · intro F _ _ f q hq
    classical
    have hset : ∀ x : Fˣ, (x ^ (q + 1) = 1 ∧ x ^ f = 1) ↔ x ^ (f.gcd (q + 1)) = 1 := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩
        exact (pow_gcd_eq_one).2 ⟨h2, h1⟩
      · intro h
        obtain ⟨a, ha⟩ := Nat.gcd_dvd_right f (q + 1)
        obtain ⟨b, hb⟩ := Nat.gcd_dvd_left f (q + 1)
        refine ⟨?_, ?_⟩
        · rw [ha, pow_mul, h, one_pow]
        · rw [hb, pow_mul, h, one_pow]
    have : Nat.card {x : Fˣ // x ^ (q + 1) = 1 ∧ x ^ f = 1} =
        Nat.card {x : Fˣ // x ^ (f.gcd (q + 1)) = 1} :=
      Nat.card_congr (Equiv.subtypeEquivRight hset)
    rw [this, card_pow_eq_one, Nat.card_eq_fintype_card, Fintype.card_units, hq]
    apply Nat.gcd_eq_right
    have h1 : q + 1 ∣ q ^ 2 - 1 := by
      have hq1 : 1 ≤ q ^ 2 ∨ q = 0 := by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inr h
        · exact Or.inl (Nat.one_le_pow _ _ h)
      refine ⟨q - 1, ?_⟩
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp
      · zify [Nat.one_le_pow 2 q h, h]
        ring
    exact (Nat.gcd_dvd_right f (q + 1)).trans h1
  · intro q n hq hn hn0
    obtain ⟨k, rfl⟩ := hn
    have hk : 0 < k := by omega
    have e := pow_mod4_even q k hk
    rw [← two_mul] at *
    have hx : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ _ hq
    rw [gcd4]
    have : (q ^ (2 * k) - 1) % 4 = (q ^ (2 * k) % 4 + 3) % 4 := by omega
    rw [this, e]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have : (q - 1) % 2 = 1 := by omega
      rw [gcd2, this]; simp [h]
    · have : (q - 1) % 2 = 0 := by omega
      rw [gcd2, this]; simp [h]
  · intro q n hq hn
    obtain ⟨k, rfl⟩ := hn
    have e := pow_mod4_odd q k
    have hx : 1 ≤ q ^ (2 * k + 1) := Nat.one_le_pow _ _ hq
    rw [gcd4, gcd4]
    have : (q ^ (2 * k + 1) - 1) % 4 = (q ^ (2 * k + 1) % 4 + 3) % 4 := by omega
    have h' : (q - 1) % 4 = (q % 4 + 3) % 4 := by omega
    rw [this, e, h']
    have hq4 : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hq2 : q % 2 = q % 4 % 2 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
    rw [hq2]
    clear hq2
    generalize q % 4 = r at hq4 ⊢
    interval_cases r <;> split_ifs <;> simp_all
  · intro q n hq hn
    obtain ⟨k, rfl⟩ := hn
    have e := pow_mod4_odd q k
    rw [gcd4, gcd4, Nat.add_mod, Nat.add_mod (q ^ _), e]
    have hq4 : q % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hq2 : q % 2 = q % 4 % 2 := (Nat.mod_mod_of_dvd q (by norm_num)).symm
    rw [hq2]
    clear hq2
    generalize q % 4 = r at hq4 ⊢
    interval_cases r <;> split_ifs <;> simp_all
  · intro q n hq hn hn0
    obtain ⟨k, rfl⟩ := hn
    have hk : 0 < k := by omega
    have e := pow_mod4_even q k hk
    rw [← two_mul] at *
    rw [gcd4, Nat.add_mod, e]
    have hx : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    rw [gcd2]
    have : (q ^ 2 - 1) % 2 = (q ^ 2 % 2 + 1) % 2 := by omega
    rw [this, Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one q with h | h <;> simp [h]
