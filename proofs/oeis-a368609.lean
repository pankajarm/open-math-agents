import OMAStatements.S_oeis_a368609
import Mathlib

namespace OMA.W204
open Finset OMA.S_oeis_a368609

theorem key (p r d : ℕ) (hp : p.Prime) (hpr : 4 * r + 5 ≤ p)
    (hd : d ∣ p * (2 * p + 2 * r + 1)) (hpd : p < d) :
    2 * (p * (2 * p + 2 * r + 1)) ≤ d ^ 2 := by
  set E := 2 * p + 2 * r + 1 with hE
  obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
  have hEodd : ¬ 2 ∣ E := by omega
  rcases (Nat.dvd_prime hp).mp hy with rfl | rfl
  · rw [one_mul] at hpd ⊢
    obtain ⟨w, hw⟩ := hz
    have hw0 : w ≠ 0 := by rintro rfl; omega
    by_cases hw1 : w = 1
    · subst hw1
      have : z = E := by omega
      subst this
      nlinarith
    · have hw2 : w ≠ 2 := by
        rintro rfl; exact hEodd ⟨z, by rw [hw]; ring⟩
      have hw3 : 3 ≤ w := by omega
      have : 3 * z ≤ E := by rw [hw]; nlinarith
      omega
  · have hz1 : z ≠ 1 := by rintro rfl; omega
    have hz0 : z ≠ 0 := by rintro rfl; omega
    have hz2 : z ≠ 2 := by
      rintro rfl; exact hEodd hz
    have hz3 : 3 ≤ z := by omega
    have h9 : 9 * y ^ 2 ≤ (y * z) ^ 2 := by
      rw [mul_pow]; have : 9 ≤ z ^ 2 := by nlinarith
      nlinarith
    have : 2 * (y * E) ≤ 9 * y ^ 2 := by rw [hE]; nlinarith
    omega

theorem aux : ∀ r : ℕ, ∃ n, NoMiddle n ∧ HasGap n (2 * (r : ℤ)) := by
  intro r
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (4 * r + 5)
  set n := p * (2 * p + 2 * r + 1) with hn
  have hp2 : 2 ≤ p := hp.two_le
  have hkey : ∀ d, d ∣ n → p < d → 2 * n ≤ d ^ 2 := fun d hd hpd => key p r d hp hpge hd hpd
  have hnpos : 0 < n := by positivity
  refine ⟨n, ⟨hnpos, ?_⟩, ?_⟩
  · intro d hd ⟨h1, h2⟩
    by_cases hdp : p < d
    · have := hkey d hd hdp; omega
    · have : d ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : 2 * p ^ 2 < n := by rw [hn]; nlinarith
      omega
  · have hbdd : BddAbove {k | InRow n k} := ⟨2 * n, fun k hk => by
      simp only [Set.mem_ofPred_eq, InRow] at hk; nlinarith⟩
    have hne : ({k | InRow n k} : Set ℕ).Nonempty := ⟨2 * p, by
      simp only [Set.mem_ofPred_eq, InRow]; constructor <;> nlinarith⟩
    obtain ⟨t, ht⟩ := hbdd.exists_isGreatest_of_nonempty hne
    have ht2p : 2 * p ≤ t := ht.2 (by simp only [Set.mem_ofPred_eq, InRow]; constructor <;> nlinarith)
    have htsq : t ^ 2 < 2 * n := by have := ht.1.2; nlinarith
    have hw0 : ∀ k, 2 * p ≤ k → k ≤ t → width n k = 0 := by
      intro k hk1 hk2
      unfold width
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hdm ⟨hkd, hdn⟩
      simp only [Finset.mem_Icc] at hdm
      have := hkey d hdn (by omega)
      have : d ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hw1 : width n (2 * p - 1) = 1 := by
      unfold width
      rw [Finset.card_eq_one]
      refine ⟨p, ?_⟩
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hd2⟩, hkd, hdn⟩
        by_contra hne
        have := hkey d hdn (by omega)
        have : d ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have : (2 * p) ^ 2 < 2 * n := by rw [hn]; nlinarith
        omega
      · rintro rfl
        exact ⟨⟨by omega, by omega⟩, by omega, dvd_mul_right _ _⟩
    refine ⟨t, 2 * p - 1, ht, hw0 t ht2p le_rfl, ⟨⟨⟨by omega, ?_⟩, hw1⟩, ?_⟩, ?_⟩
    · have : (2 * p - 1) * (2 * p - 1 + 1) ≤ 2 * p * (2 * p + 1) := by
        rw [Nat.sub_add_cancel (by omega)]
        calc (2 * p - 1) * (2 * p) ≤ (2 * p + 1) * (2 * p) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * p * (2 * p + 1) := by ring
      have : 2 * p * (2 * p + 1) ≤ 2 * n := by rw [hn]; nlinarith
      omega
    · rintro k ⟨hk, hkw⟩
      have hkt : k ≤ t := ht.2 hk
      by_contra hlt
      have := hw0 k (by omega) hkt
      omega
    · have hc : (((2 * p - 1 : ℕ) : ℝ) + 1) = 2 * (p : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hX : ((n : ℝ) + 1) / (2 * (p : ℝ)) - 2 * (p : ℝ) / 2 =
          (r : ℝ) + (p + 1) / (2 * p) := by
        rw [hn]; push_cast; field_simp; ring
      rw [hX]
      have hceil : ⌈(r : ℝ) + (p + 1) / (2 * p)⌉ = (r : ℤ) + 1 := by
        rw [Int.ceil_eq_iff]
        have h1 : 0 < ((p : ℝ) + 1) / (2 * p) := by positivity
        have h2 : ((p : ℝ) + 1) / (2 * p) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          linarith
        push_cast
        constructor <;> linarith
      rw [hceil]; ring

end OMA.W204

theorem OMA.solution : type_of% @OMA.S_oeis_a368609.main := OMA.W204.aux
