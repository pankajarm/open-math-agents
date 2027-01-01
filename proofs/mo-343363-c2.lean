import OMAStatements.S_mo_343363_c2
import Mathlib

namespace W1_mo_343363

open OMA.S_mo_343363_c2

lemma asc_strictMono : StrictMono (fun k : ℕ => Nat.ascFactorial (k + 1) (k + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  show (k + 1).ascFactorial (k + 1) < (k + 1 + 1).ascFactorial (k + 1 + 1)
  have h1 : (k + 1).ascFactorial (k + 1) ≤ (k + 1 + 1).ascFactorial (k + 1) :=
    Nat.ascFactorial_le (k + 1) (by omega)
  have h2 : 0 < (k + 1 + 1).ascFactorial (k + 1) := Nat.ascFactorial_pos (k + 1) (k + 1)
  have h3 : (k + 1 + 1).ascFactorial (k + 1 + 1) =
      (k + 1 + 1 + (k + 1)) * (k + 1 + 1).ascFactorial (k + 1) := Nat.ascFactorial_succ
  rw [h3]
  nlinarith

lemma S_pos : ∀ a b : ℕ, 1 ≤ b → b ≤ a → 0 < Nat.stirlingSecond a b := by
  intro a
  induction a with
  | zero => intro b hb hba; omega
  | succ a ih =>
    intro b hb hba
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    rw [Nat.stirlingSecond_succ_succ]
    by_cases hc : c + 1 ≤ a
    · have := ih (c + 1) (by omega) hc
      positivity
    · have : c = a := by omega
      subst this
      rw [Nat.stirlingSecond_self]
      omega

lemma S_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ Nat.stirlingSecond (2 * n) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.stirlingSecond_succ_succ]
  have := S_pos (2 * k + 1) (k + 1) (by omega) (by omega)
  nlinarith

lemma aliquot_bound (N t : ℕ) (h : aliquot N = t) (ht : 2 ≤ t) : N ≤ t * t := by
  have hN0 : N ≠ 0 := by rintro rfl; simp [aliquot] at h; omega
  have hN1 : N ≠ 1 := by rintro rfl; simp [aliquot] at h; omega
  have hN2 : 2 ≤ N := by omega
  have hnp : ¬ N.Prime := by
    intro hp
    have := Nat.sum_properDivisors_eq_one_iff_prime.2 hp
    unfold aliquot at h
    omega
  have hlt := (Nat.not_prime_iff_minFac_lt hN2).1 hnp
  set p := N.minFac
  have hp2 : 2 ≤ p := (Nat.minFac_prime hN1).two_le
  have hpd : p ∣ N := Nat.minFac_dvd N
  have he : N / p ∣ N := Nat.div_dvd_of_dvd hpd
  have helt : N / p < N := Nat.div_lt_self (by omega) (by omega)
  have hpt : p ≤ t := by
    rw [← h]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.2 ⟨hpd, hlt⟩)
  have het : N / p ≤ t := by
    rw [← h]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_properDivisors.2 ⟨he, helt⟩)
  calc N = p * (N / p) := (Nat.mul_div_cancel' hpd).symm
    _ ≤ t * t := Nat.mul_le_mul hpt het

end W1_mo_343363

open W1_mo_343363 OMA.S_mo_343363_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_343363_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Sol aliquot
    decide +kernel
  · intro n m m' h h'
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := h.2.1; omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', m' = k' + 1 := ⟨m' - 1, by have := h'.2.1; omega⟩
    have := asc_strictMono.injective (h.2.2.symm.trans h'.2.2)
    omega
  · intro n hn
    unfold Sol aliquot
    rw [show Nat.ascFactorial 1 1 = 1 by rfl, Nat.sum_properDivisors_eq_one_iff_prime]
    exact ⟨fun h => h.2.2, fun h => ⟨hn, le_rfl, h⟩⟩
  · intro m hm
    have ht : 2 ≤ Nat.ascFactorial m m :=
      le_trans hm (le_trans (le_self_pow (by omega) (by omega)) (Nat.pow_succ_le_ascFactorial m m))
    apply (Set.finite_Iic (Nat.ascFactorial m m * Nat.ascFactorial m m)).subset
    intro n hn
    obtain ⟨hn1, _, hs⟩ := hn
    exact le_trans (S_ge n hn1) (aliquot_bound _ _ hs ht)
