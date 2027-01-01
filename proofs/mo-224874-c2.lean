import OMAStatements.S_mo_224874_c2
import Mathlib

namespace X2_224874

lemma gcd_mod2 (a b : ℕ) : Nat.gcd a b % 2 = if a % 2 = 0 ∧ b % 2 = 0 then 0 else 1 := by
  split_ifs with h
  · exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2))
  · rcases Nat.mod_two_eq_zero_or_one (Nat.gcd a b) with h2 | h2
    · exfalso; apply h
      have hd := Nat.dvd_of_mod_eq_zero h2
      exact ⟨Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_left a b)),
        Nat.mod_eq_zero_of_dvd (hd.trans (Nat.gcd_dvd_right a b))⟩
    · exact h2

lemma gcd_gcd_mod (N a b : ℕ) : Nat.gcd (Nat.gcd a b) N = Nat.gcd (Nat.gcd (a % N) (b % N)) N := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (Nat.gcd a b) N ∣ N := Nat.gcd_dvd_right _ _
    have ha : Nat.gcd (Nat.gcd a b) N ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hb : Nat.gcd (Nat.gcd a b) N ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_mod_iff h1).2 ha) ((Nat.dvd_mod_iff h1).2 hb)) h1
  · have h1 : Nat.gcd (Nat.gcd (a % N) (b % N)) N ∣ N := Nat.gcd_dvd_right _ _
    have ha : Nat.gcd (Nat.gcd (a % N) (b % N)) N ∣ a % N :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have hb : Nat.gcd (Nat.gcd (a % N) (b % N)) N ∣ b % N :=
      (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_mod_iff h1).1 ha) ((Nat.dvd_mod_iff h1).1 hb)) h1

lemma gcd_wit (N : ℕ) (h : 1 ≤ N) : Nat.gcd (N - 1) (2 * N - 1) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have h1 := Nat.gcd_dvd_left k (2 * k + 1)
  have h2 := Nat.gcd_dvd_right k (2 * k + 1)
  have h3 : Nat.gcd k (2 * k + 1) ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 2)).1 h2
  exact Nat.dvd_one.1 h3

end X2_224874

open X2_224874 in
theorem OMA.solution : type_of% @OMA.S_mo_224874_c2.main := by
  refine ⟨fun N => ⟨fun H => ?_, fun hN => ?_⟩, gcd_gcd_mod⟩
  · by_contra hN
    push Not at hN
    have h := H (N - 1) (N - 1) (N - 1) (2 * N - 1) rfl (by
      rw [show 2 * N - 1 = (N - 1) + N * 1 by omega, Nat.add_mul_mod_self_left])
    rw [Nat.gcd_self, gcd_wit N (by omega), Nat.mod_eq_of_lt (by omega : N - 1 < N),
      Nat.mod_eq_of_lt (by omega : 1 < N)] at h
    omega
  · intro a b a' b' ha hb
    interval_cases N
    · simp only [Nat.mod_zero] at ha hb ⊢
      rw [ha, hb]
    · rw [Nat.mod_one, Nat.mod_one]
    · rw [gcd_mod2, gcd_mod2, ha, hb]
