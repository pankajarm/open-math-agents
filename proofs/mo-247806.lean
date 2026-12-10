import OMAStatements.S_mo_247806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247806.main := by
  intro s hs
  set f : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s with hf
  have hsum : Summable f := Complex.summable_one_div_nat_cpow.mpr hs
  have hs0 : s ≠ 0 := by
    rintro rfl; norm_num at hs
  have h0 : f 0 = 0 := by simp [hf, Complex.zero_cpow hs0]
  have h1 : f 1 = 1 := by simp [hf]
  let A : Set ℕ := {n | 1 < n ∧ ¬ n.Prime}
  let B : Set ℕ := {p | p.Prime}
  let C : Set ℕ := {0, 1}
  have hsplit : ∀ n, f n = C.indicator f n + A.indicator f n + B.indicator f n := by
    intro n
    by_cases hp : n.Prime
    · have : ¬ (n = 0 ∨ n = 1) := by
        rintro (rfl | rfl) <;> simp_all [Nat.not_prime_zero, Nat.not_prime_one]
      simp [A, B, C, Set.indicator, hp, this]
    · by_cases hn : 1 < n
      · have : ¬ (n = 0 ∨ n = 1) := by omega
        simp [A, B, C, Set.indicator, hp, hn, this]
      · have : n = 0 ∨ n = 1 := by omega
        simp [A, B, C, Set.indicator, hp, hn, this]
  have hC : ∑' n, C.indicator f n = 1 := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [C, Set.indicator, h0, h1]
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      simp [C, Set.indicator, hb]
  have e1 : (∑' n : {n : ℕ // 1 < n ∧ ¬ n.Prime}, 1 / ((n : ℕ) : ℂ) ^ s) = ∑' n, A.indicator f n :=
    tsum_subtype A f
  have e2 : (∑' p : {p : ℕ // p.Prime}, 1 / ((p : ℕ) : ℂ) ^ s) = ∑' n, B.indicator f n :=
    tsum_subtype B f
  rw [e1, e2, zeta_eq_tsum_one_div_nat_cpow hs]
  have hz : (∑' n : ℕ, 1 / (n : ℂ) ^ s) = ∑' n, f n := rfl
  rw [hz, tsum_congr hsplit, (hsum.indicator C |>.add (hsum.indicator A)).tsum_add (hsum.indicator B),
    (hsum.indicator C).tsum_add (hsum.indicator A), hC]
