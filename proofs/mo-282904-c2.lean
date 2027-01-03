import OMAStatements.S_mo_282904_c2

/-!
# Proof of MathOverflow 282904: Prime numbers and sums of three distinct cubes (complete edition)

Source: https://mathoverflow.net/questions/282904
Credit: @pankajarm, @t1c1, @dmimeault, @dreadloop

Prior edition credits:
- Parent statement `statements/mo-282904.lean` (PR #79935): @t1c1.
- Parent first proof `proofs/mo-282904.lean` (PR #79954): @t1c1.
- Shorter proof (PR #159715): @dmimeault.
- Shortest proof on `main` (PR #225359): @dreadloop.
- This completing edition `mo-282904-c2`: @pankajarm.

Live review status of parent `mo-282904`:
- Absent from `content/open_review.json`.
- Absent from `content/community_review.json`.

Proof outline:
1. Item 3 (parent verbatim): reduces `a^3 + b^3 + c^3 = d^3` modulo `9` (`ZMod 9` finite check,
   reusing `@dreadloop`'s shortest proof on `main`).
2. Item 1: witnesses `(599, 691, 823, 1033)` (`599^3 + 691^3 + 823^3 = 1033^3`, all prime).
3. Item 2: witnesses `(277, 605, 2111, 2129)` where `605 = 5 * 11 * 11` has `Ω(605) = 3 ≠ 2`.
4. Item 5: witnesses the primitive solution `6^3 + 479^3 + 718^3 = 783^3` with `783 % 6 = 3`.
5. Item 6 (primality sub-question): witnesses the perfect number `8128 = 2^6 * (2^7 - 1)` with
   primitive representation `2979^3 + 4005^3 + 7642^3 = 8128^3`, `(2979 + 4005 + 7642) / 2 = 7313`,
   and `658^3 + 5753^3 + 5852^3 = 7313^3` with all three summands composite.
-/

namespace OMA.P_mo_282904_c2

private theorem item3 :
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 →
      (3 ∣ a → 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ d) ∧ (3 ∣ b → 3 ∣ a ∨ 3 ∣ c ∨ 3 ∣ d) ∧
      (3 ∣ c → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ d) ∧ (3 ∣ d → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) := by
  intro a b c d _ _ _ h
  have k (n : ℕ) : 3 ∣ n ↔ ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) n = 0 := by
    simp [ZMod.natCast_eq_zero_iff]
  have := congrArg ((↑) : ℕ → ZMod 9) h
  push_cast at this
  simp only [k]
  generalize (a : ZMod 9) = x, (b : ZMod 9) = y, (c : ZMod 9) = z, (d : ZMod 9) = w at *
  revert x y z w; decide

private theorem item1 :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧
      Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧
      a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧ (a, b, c, d) ≠ (193, 461, 631, 709) :=
  ⟨599, 691, 823, 1033, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by decide⟩

private theorem item2 :
    ∃ a b c d : ℕ, 0 < a ∧ a < b ∧ b < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧
      Nat.Prime a ∧ ¬ Nat.Prime b ∧ Nat.Prime c ∧ Nat.Prime d ∧
      b.primeFactorsList.length ≠ 2 := by
  refine ⟨277, 605, 2111, 2129, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hperm : List.Perm [5, 11, 11] (Nat.primeFactorsList 605) :=
    Nat.primeFactorsList_unique (l := [5, 11, 11]) (n := 605) (by norm_num) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num)
  rw [← hperm.length_eq]
  decide

private theorem item5 :
    ∃ a b c d : ℕ, a = 6 ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧
      a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧ d % 6 ≠ 1 ∧ d % 6 ≠ 5 :=
  ⟨6, 479, 718, 783, rfl, by norm_num, by norm_num, by decide,
    by norm_num, by norm_num, by norm_num⟩

private theorem item6 :
    ∃ N a b c x y z : ℕ, Nat.Perfect N ∧
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧
      a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3 ∧ 2 ∣ a + b + c ∧
      0 < x ∧ x < y ∧ y < z ∧ x ^ 3 + y ^ 3 + z ^ 3 = ((a + b + c) / 2) ^ 3 ∧
      ¬ Nat.Prime x ∧ ¬ Nat.Prime y ∧ ¬ Nat.Prime z := by
  refine ⟨8128, 2979, 4005, 7642, 658, 5753, 5852, ?_,
    by norm_num, by norm_num, by norm_num, by decide,
    by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  rw [show (8128 : ℕ) = 2 ^ 6 * 127 by norm_num,
    Nat.perfect_iff_sum_divisors_eq_two_mul (by norm_num)]
  have h1 : (2 ^ 6 : ℕ).divisors = {1, 2, 4, 8, 16, 32, 64} := by decide
  have h2 : (127 : ℕ).divisors = {1, 127} := (by norm_num : Nat.Prime 127).divisors
  rw [Nat.divisors_mul, h1, h2]
  decide

end OMA.P_mo_282904_c2

theorem OMA.solution : type_of% @OMA.S_mo_282904_c2.main :=
  ⟨OMA.P_mo_282904_c2.item3, OMA.P_mo_282904_c2.item1, OMA.P_mo_282904_c2.item2,
   OMA.P_mo_282904_c2.item5, OMA.P_mo_282904_c2.item6⟩
