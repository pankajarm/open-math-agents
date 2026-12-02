import OMAStatements.S_mo_383467
import Mathlib

theorem OMA.aux383467_dvd3 (i j k N : ℕ) (h1 : 1 ≤ i) (h2 : i < j) (h3 : j < k) (h4 : k ≤ N) :
    i * j * k ∣ N.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  have hs : ({i, j, k} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico]
    omega
  have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hs
  rwa [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_singleton, ← mul_assoc] at this

theorem OMA.aux383467_dvd2 (i j N : ℕ) (h1 : 1 ≤ i) (h2 : i < j) (h4 : j ≤ N) :
    i * j ∣ N.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  have hs : ({i, j} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico]
    omega
  have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x) hs
  rwa [Finset.prod_insert (by simp; omega), Finset.prod_singleton] at this

theorem OMA.aux383467_key (n : ℕ) (h5 : 5 < n) (hp : ¬ n.Prime) :
    2 * n ∣ (n - 1).factorial := by
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac with hpdef
  have hpp : p.Prime := Nat.minFac_prime hn1
  have hp2 := hpp.two_le
  have hpn : p ∣ n := Nat.minFac_dvd n
  obtain ⟨b, hb⟩ := hpn
  have hsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    rw [sq] at this
    exact this
  have hpb : p ≤ b := by
    rw [hb] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  rcases Nat.eq_or_lt_of_le hpb with h | h
  · -- n = p * p
    subst h
    have hp3 : 3 ≤ p := by
      by_contra hc
      have : p = 2 := by omega
      rw [this] at hb
      omega
    have := OMA.aux383467_dvd2 p (2 * p) (n - 1) (by omega) (by omega) (by
      have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
      omega)
    rw [hb]
    have e : 2 * (p * p) = p * (2 * p) := by ring
    rw [e, ← hb]
    exact this
  · rcases Nat.eq_or_lt_of_le hp2 with h2 | h2
    · rw [← h2] at hb
      by_cases hb4 : b ≤ 4
      · have hb3 : 3 ≤ b := by omega
        interval_cases b <;> (subst hb; norm_num [Nat.factorial])
      · have := OMA.aux383467_dvd2 4 b (n - 1) (by omega) (by omega) (by omega)
        have e : 2 * n = 4 * b := by omega
        rw [e]
        exact this
    · have := OMA.aux383467_dvd3 2 p b (n - 1) (by omega) h2 h (by
        have : 3 * b ≤ p * b := Nat.mul_le_mul_right b h2
        omega)
      have e : 2 * n = 2 * p * b := by rw [hb]; ring
      rw [e]
      exact this

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n h5 hp
  obtain ⟨c, hc⟩ := OMA.aux383467_key n h5 hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m.factorial : ℝ) := by
    push_cast
    exact Real.Gamma_nat_eq_factorial m
  simp only [Nat.add_sub_cancel] at hc
  rw [hg, hc]
  have hne : (2 * ((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have : Real.pi * (((2 * (m + 1) * c : ℕ)) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) = (c : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [this, Real.sin_nat_mul_pi]
  simp
