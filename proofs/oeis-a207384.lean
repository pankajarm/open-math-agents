import OMAStatements.S_oeis_a207384
import Mathlib

namespace OMA.W230A

theorem gmono {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) : a / Real.log a ≤ b / Real.log b := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have h := Real.log_div_self_antitoneOn (show a ∈ Set.Ici (Real.exp 1) from le_trans he ha)
    (show b ∈ Set.Ici (Real.exp 1) from le_trans he (le_trans ha hab)) hab
  simp only at h
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hpa : 0 < Real.log a / a := div_pos hla (by linarith)
  have h2 := one_div_le_one_div_of_le (div_pos hlb (by linarith)) h
  rw [one_div_div, one_div_div] at h2
  exact h2

theorem g24 : (2 : ℝ) / Real.log 2 = 4 / Real.log 4 := by
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [this]
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  field_simp
  ring

theorem key (x y : ℕ) (hx : 1 ≤ x) (hxy : x + 2 ≤ y) :
    OMA.S_oeis_a207384.realTerm x + 2 ≤ OMA.S_oeis_a207384.realTerm y := by
  unfold OMA.S_oeis_a207384.realTerm
  have hxy' : (x : ℝ) + 2 ≤ y := by exact_mod_cast hxy
  have hg : ((x : ℝ) + 1) / Real.log ((x : ℝ) + 1) ≤ ((y : ℝ) + 1) / Real.log ((y : ℝ) + 1) := by
    rcases Nat.lt_or_ge x 2 with h | h
    · have : x = 1 := by omega
      subst this
      have hy : (4 : ℝ) ≤ (y : ℝ) + 1 := by
        have : (3 : ℝ) ≤ y := by exact_mod_cast (show 3 ≤ y by omega)
        linarith
      norm_num
      rw [g24]
      exact gmono (by norm_num) hy
    · have : (2 : ℝ) ≤ x := by exact_mod_cast h
      exact gmono (by linarith) (by linarith)
  linarith

theorem pc (n : ℕ) : (n + 1).primeCounting ≤ n.primeCounting + 1 := by
  show Nat.count Nat.Prime (n + 1 + 1) ≤ Nat.count Nat.Prime (n + 1) + 1
  rw [Nat.count_succ]
  split_ifs <;> omega

end OMA.W230A

open Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := by
  intro n _
  classical
  unfold OMA.S_oeis_a207384.gap
  set s := (Finset.Icc 1 (OMA.S_oeis_a207384.integerTerm (n + 1))).filter
    (fun k => (OMA.S_oeis_a207384.integerTerm n : ℝ) ≤ OMA.S_oeis_a207384.realTerm k ∧
      OMA.S_oeis_a207384.realTerm k < OMA.S_oeis_a207384.integerTerm (n + 1)) with hs
  have hI : (OMA.S_oeis_a207384.integerTerm (n + 1) : ℝ) ≤ OMA.S_oeis_a207384.integerTerm n + 2 := by
    have : OMA.S_oeis_a207384.integerTerm (n + 1) ≤ OMA.S_oeis_a207384.integerTerm n + 2 := by
      unfold OMA.S_oeis_a207384.integerTerm
      have := OMA.W230A.pc n
      omega
    exact_mod_cast this
  have H : ∀ x ∈ s, ∀ y ∈ s, x + 2 ≤ y → False := by
    intro x hx y hy hxy
    rw [hs, Finset.mem_filter, Finset.mem_Icc] at hx hy
    have := OMA.W230A.key x y hx.1.1 hxy
    linarith [hx.2.1, hy.2.2]
  have hc : s.card ≤ 2 := by
    by_contra hcon
    replace hcon : 2 < s.card := by omega
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ := Finset.two_lt_card.mp hcon
    have : a + 2 ≤ b ∨ b + 2 ≤ a ∨ a + 2 ≤ c ∨ c + 2 ≤ a ∨ b + 2 ≤ c ∨ c + 2 ≤ b := by omega
    rcases this with h | h | h | h | h | h
    · exact H a ha b hb h
    · exact H b hb a ha h
    · exact H a ha c hc h
    · exact H c hc a ha h
    · exact H b hb c hc h
    · exact H c hc b hb h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
