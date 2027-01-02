import OMAStatements.S_oeis_a340797_c2
import Mathlib

open OMA.S_oeis_a340797_c2

namespace P_oeis_a340797_c2

theorem braz_mul (a b : ℕ) (ha : 2 ≤ a) (hb : a + 2 ≤ b) : Brazilian (a * b) := by
  refine ⟨b - 1, by omega, ?_, ?_⟩
  · have : b - 1 + 1 = b := by omega
    rw [this]
    nlinarith
  · have e : a * b = a + (b - 1) * a := by
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [e, Nat.digits_add _ (by omega) _ _ (by omega) (Or.inr (by omega)),
      Nat.digits_of_lt _ a (by omega) (by omega)]
    simp

theorem braz_big (m : ℕ) (h7 : 7 ≤ m) (hp : ¬ m.Prime) (hsq : ¬ ∃ p : ℕ, p.Prime ∧ m = p ^ 2) :
    Brazilian m := by
  have hm1 : m ≠ 1 := by omega
  set p := m.minFac with hpdef
  have hpp : p.Prime := Nat.minFac_prime hm1
  have hpd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨c, hc⟩ := hpd
  have hp2 := hpp.two_le
  have hpc : p ≤ c := by
    have hc1 : c ≠ 1 := by
      rintro rfl
      rw [mul_one] at hc
      exact hp (hc ▸ hpp)
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have : p ≤ c.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hc1).two_le
      (dvd_trans (Nat.minFac_dvd c) ⟨p, by rw [hc, mul_comm]⟩)
    exact this.trans (Nat.minFac_le (Nat.pos_of_ne_zero hc0))
  rcases Nat.lt_or_ge (p + 1) c with h | h
  · rw [hc]; exact braz_mul p c hp2 (by omega)
  · exfalso
    rcases Nat.eq_or_lt_of_le hpc with h' | h'
    · exact hsq ⟨p, hpp, by rw [hc, ← h', sq]⟩
    · have hcp : c = p + 1 := by omega
      have hev : 2 ∣ m := by
        rw [hc, hcp]
        exact (Nat.even_mul_succ_self p).two_dvd
      have : p ≤ 2 := Nat.minFac_le_of_dvd le_rfl hev
      have hp2' : p = 2 := by omega
      rw [hc, hcp, hp2'] at h7
      omega

theorem not_braz_small (m : ℕ) (h1 : 1 ≤ m) (h6 : m ≤ 6) : ¬ Brazilian m := by
  rintro ⟨b, hb2, hbm, hd⟩
  have hb4 : b ≤ 4 := by omega
  interval_cases b <;> interval_cases m <;> simp_all

end P_oeis_a340797_c2

open P_oeis_a340797_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340797_c2.main := by
  refine ⟨braz_mul, braz_big, not_braz_small, ?_⟩
  intro n hn
  classical
  unfold tau brazilCount
  have hsplit := Finset.card_filter_add_card_filter_not (s := n.divisors) (p := Brazilian)
  have hsub : n.divisors.filter (fun d => ¬ Brazilian d) ⊆
      Finset.Icc 1 6 ∪ (n.primeFactors ∪ n.primeFactors.image (fun p => p ^ 2)) := by
    intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, _⟩, hnb⟩ := hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hdn; omega
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Nat.mem_primeFactors]
    by_cases h7 : d ≤ 6
    · exact Or.inl ⟨Nat.pos_of_ne_zero hd0, h7⟩
    · right
      by_cases hpr : d.Prime
      · exact Or.inl ⟨hpr, hdn, by omega⟩
      · by_cases hsq : ∃ p : ℕ, p.Prime ∧ d = p ^ 2
        · obtain ⟨p, hp, rfl⟩ := hsq
          exact Or.inr ⟨p, ⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hdn, by omega⟩, rfl⟩
        · exact absurd (braz_big d (by omega) hpr hsq) hnb
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le (Finset.Icc 1 6) (n.primeFactors ∪ n.primeFactors.image (fun p => p ^ 2))
  have hu2 := Finset.card_union_le n.primeFactors (n.primeFactors.image (fun p => p ^ 2))
  have hi := Finset.card_image_le (s := n.primeFactors) (f := fun p => p ^ 2)
  simp only [Nat.card_Icc] at hu
  omega
