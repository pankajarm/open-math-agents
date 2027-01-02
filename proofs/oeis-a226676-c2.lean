import OMAStatements.S_oeis_a226676_c2
import Mathlib

namespace OMA.P_oeis_a226676_c2
open OMA.S_oeis_a226676_c2

theorem three_dvd_T_of_dvd {k y : ℤ} (hk : Odd k) (h3 : 3 ∣ k) (hy : 3 ∣ y) : 3 ∣ T k y := by
  obtain ⟨t, rfl⟩ := hk
  unfold T
  split_ifs
  all_goals omega

theorem three_dvd_T_of_odd {k y : ℤ} (hk : Odd k) (h3 : 3 ∣ k) (hy : ¬ 2 ∣ y) : 3 ∣ T k y := by
  obtain ⟨t, rfl⟩ := hk
  unfold T
  split_ifs
  all_goals omega

theorem halve {k y : ℤ} (hy : 2 ∣ y) : T k y * 2 = y := by
  unfold T
  rw [if_pos hy]
  omega

theorem exists_odd {k x : ℤ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) (hper : (T k)^[n] x = x) :
    ∃ i, i < n ∧ ¬ 2 ∣ (T k)^[i] x := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i, i ≤ n → (T k)^[i] x * 2 ^ i = x := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := halve (k := k) (hcon i (by omega))
      rw [Function.iterate_succ_apply', pow_succ]
      calc T k ((T k)^[i] x) * (2 ^ i * 2) = (T k ((T k)^[i] x) * 2) * 2 ^ i := by ring
        _ = x := by rw [h2, h1]
  have h := key n le_rfl
  rw [hper] at h
  have h2 : (2 : ℤ) ≤ 2 ^ n := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  nlinarith

theorem not_three_dvd {n : ℕ} {k : ℤ} (hk : Odd k) (hc : HasPrimCycle n k) : ¬ 3 ∣ k := by
  intro h3
  obtain ⟨x, hx0, hper, _, _, hgcd⟩ := hc
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hgcd
    · exact h
  obtain ⟨i, hin, hodd⟩ := exists_odd hn hx0 hper
  have hall : ∀ j, (T k)^[i + 1 + j] x = (T k)^[i + 1 + j] x ∧ 3 ∣ (T k)^[i + 1 + j] x := by
    intro j
    induction j with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [Nat.add_zero, Function.iterate_succ_apply']
      exact three_dvd_T_of_odd hk h3 hodd
    | succ j ih =>
      refine ⟨rfl, ?_⟩
      rw [show i + 1 + (j + 1) = (i + 1 + j) + 1 by omega, Function.iterate_succ_apply']
      exact three_dvd_T_of_dvd hk h3 ih.2
  have hdvd : (3 : ℤ) ∣ (Finset.range n).gcd (fun i => (T k)^[i] x) := by
    apply Finset.dvd_gcd
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    have hrep : (T k)^[j] x = (T k)^[i + 1 + (j + n - (i + 1))] x := by
      rw [show i + 1 + (j + n - (i + 1)) = j + n by omega, Function.iterate_add_apply, hper]
    rw [hrep]
    exact (hall _).2
  rw [hgcd] at hdvd
  norm_num at hdvd

end OMA.P_oeis_a226676_c2

open OMA.S_oeis_a226676_c2 OMA.P_oeis_a226676_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a226676_c2.main := by
  intro n k hk hc
  have h3 := not_three_dvd hk hc
  have h2 : ¬ (2 : ℤ) ∣ k := by
    obtain ⟨t, rfl⟩ := hk
    omega
  have hd6 : (Int.gcd k 6 : ℤ) ∣ 6 := Int.gcd_dvd_right ..
  have hdk : (Int.gcd k 6 : ℤ) ∣ k := Int.gcd_dvd_left ..
  have hle : Int.gcd k 6 ∣ 6 := by exact_mod_cast hd6
  have hmem : Int.gcd k 6 ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hle, by norm_num⟩
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact h
  · rw [h] at hdk; exact absurd (by exact_mod_cast hdk) h2
  · rw [h] at hdk; exact absurd (by exact_mod_cast hdk) h3
  · rw [h] at hdk
    exact absurd (dvd_trans (by norm_num : (2 : ℤ) ∣ 6) (by exact_mod_cast hdk)) h2
