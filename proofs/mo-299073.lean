import OMAStatements.S_mo_299073
import Mathlib

theorem OMA.S_mo_299073.cop_iff (k y : ℕ) (hk : 1 < k) :
    Nat.Coprime k (primorial y) ↔ y < k.minFac := by
  constructor
  · intro h
    by_contra hle
    have hle := not_lt.mp hle
    have hp : (k.minFac).Prime := Nat.minFac_prime (by omega)
    have hd : k.minFac ∣ primorial y := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp [hp]
      omega
    have h5 := Nat.dvd_gcd (Nat.minFac_dvd k) hd
    rw [Nat.Coprime.gcd_eq_one h] at h5
    have := Nat.dvd_one.mp h5
    exact hp.one_lt.ne' this
  · intro h
    unfold primorial
    apply Nat.Coprime.prod_right
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hq.2]
    intro hd
    have := Nat.minFac_le_of_dvd hq.2.two_le hd
    omega

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  refine ⟨fun a x y => ?_, fun x y S hS => ?_⟩
  · unfold OMA.S_mo_299073.surviving
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => (a n).minFac)
      (t := Finset.Ioc y ((Finset.Icc 1 x).sup a))]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.filter_filter]
      congr 1
      apply Finset.filter_congr
      intro n _
      simp only [Finset.mem_Ioc] at hp
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        rw [OMA.S_mo_299073.cop_iff _ _ h1, h3]
        exact hp.1
    · intro n hn
      obtain ⟨hn, h1, h2⟩ := Finset.mem_filter.mp hn
      rw [OMA.S_mo_299073.cop_iff _ _ h1] at h2
      refine Finset.mem_Ioc.mpr ⟨h2, ?_⟩
      exact (Nat.minFac_le (by omega)).trans (Finset.le_sup (f := a) hn)
  · obtain ⟨p, hyp, hp⟩ := Nat.exists_infinite_primes (y + 1)
    refine ⟨fun n => if n ∈ S then p else 1, fun n => ?_, fun N => ?_, ?_⟩
    · show 0 < if n ∈ S then p else 1
      split_ifs
      · exact hp.pos
      · exact one_pos
    · refine ⟨max N (x + 1), le_max_left _ _, ?_⟩
      have : max N (x + 1) ∉ S := by
        intro h
        have := Finset.mem_Icc.mp (hS h)
        omega
      simp [this]
    · ext n
      unfold OMA.S_mo_299073.surviving
      simp only [Finset.mem_filter]
      by_cases hn : n ∈ S
      · simp only [hn, if_true, iff_true]
        refine ⟨hS hn, hp.one_lt, ?_⟩
        rw [OMA.S_mo_299073.cop_iff _ _ hp.one_lt, hp.minFac_eq]
        omega
      · simp [hn]
