import OMAStatements.S_oeis_a077800_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a077800_c2

private theorem overlap (p : Nat) (h : lower p) (g : upper p) : p = 5 := by
  have hb := g.2.two_le
  have h₀ : ¬ 3 ∣ p := (Nat.prime_def_lt'.mp h.1).2 3 (by decide) (by omega)
  have h₁ : ¬ 3 ∣ p+2 := (Nat.prime_def_lt'.mp h.2).2 3 (by decide) (by omega)
  have h₂ : 3 ∣ p-2 := by
    have r : p%3 = 0 ∨ p%3 = 1 ∨ p%3 = 2 := by omega
    rcases r with r|r|r
    · exact False.elim (h₀ (by omega))
    · exact False.elim (h₁ (by omega))
    · omega
  by_cases he : 3 < p-2
  · exact False.elim ((Nat.prime_def_lt'.mp g.2).2 3 (by decide) he h₂)
  · omega

private theorem equalOff (w : Nat → Rat) (p : Nat) (hp : p ≠ 5) :
    listed w p = distinct w p := by
  by_cases h : lower p
  · have hg : ¬ upper p := fun hg => hp (overlap p h hg)
    simp [listed,distinct,hg,Rat.add_zero]
  · by_cases g : upper p <;> simp [listed,distinct,h,g,Rat.zero_add]

private theorem correct (w : Nat → Rat) (n : Nat) :
    prefixSum (listed w) n = prefixSum (distinct w) n + if 5 < n then w 5 else 0 := by
  induction n with
  | zero => simp [prefixSum,Rat.add_zero]
  | succ n ih =>
    rw [prefixSum,prefixSum,ih]
    by_cases he : n = 5
    · subst n
      have ha : lower 5 := by decide
      have hb : upper 5 := by decide
      have hv : listed w 5 = w 5 + w 5 := by rw [listed,if_pos ha,if_pos hb]
      have hd : distinct w 5 = w 5 := by rw [distinct,if_pos (Or.inl ha)]
      rw [hv,hd,if_neg (show ¬5 < (5:Nat) by decide),if_pos (show 5 < (5:Nat)+1 by decide),
          Rat.add_zero,Rat.add_assoc]
    · rw [equalOff w n he]
      by_cases hl : 5 < n
      · rw [if_pos hl,if_pos (show 5 < n+1 by omega),Rat.add_assoc,Rat.add_assoc,
          Rat.add_comm (w 5) (distinct w n)]
      · rw [if_neg hl,if_neg (show ¬5 < n+1 by omega),Rat.add_zero,Rat.add_zero]

private theorem shift (a b : Rat) (n : Nat) (hn : 6 ≤ n) :
    (a + 1/5 < prefixSum (listed reciprocal) n ∧
      prefixSum (listed reciprocal) n < b + 1/5) ↔
    (a < prefixSum (distinct reciprocal) n ∧ prefixSum (distinct reciprocal) n < b) := by
  rw [correct,if_pos (show 5 < n by omega),show reciprocal 5 = 1/5 by simp [reciprocal],
    Rat.add_lt_add_right,Rat.add_lt_add_right]

theorem OMA.solution : type_of% @OMA.S_oeis_a077800_c2.main := by
  refine ⟨correct,fun a b => ?_⟩
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m+6,fun n hn => (shift a b n (by omega)).mp (h n (by omega))⟩
  · rintro ⟨m,h⟩
    exact ⟨m+6,fun n hn => (shift a b n (by omega)).mpr (h n (by omega))⟩
