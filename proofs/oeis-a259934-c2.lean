import OMAStatements.S_oeis_a259934_c2
import Mathlib

namespace K3D_a259934

open OMA.S_oeis_a259934_c2

theorem pair_card (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (fun x => ¬ x * x ≤ n)).card =
      (n.divisors.filter (fun x => x * x < n)).card := by
  apply Finset.card_nbij' (fun x => n / x) (fun x => n / x)
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hxn, _⟩, hlt⟩ := hx
    refine ⟨⟨Nat.div_dvd_of_dvd hxn, hn⟩, ?_⟩
    have hxy : x * (n / x) = n := Nat.mul_div_cancel' hxn
    have hy : n / x < x := by
      by_contra h
      push_neg at h
      have : x * x ≤ x * (n / x) := Nat.mul_le_mul_left x h
      omega
    have hy0 : 0 < n / x := by
      rcases Nat.eq_zero_or_pos (n / x) with h | h
      · rw [h] at hxy
        omega
      · exact h
    nlinarith
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hxn, _⟩, hlt⟩ := hx
    refine ⟨⟨Nat.div_dvd_of_dvd hxn, hn⟩, ?_⟩
    have hxy : x * (n / x) = n := Nat.mul_div_cancel' hxn
    have hy : x < n / x := by
      by_contra h
      push_neg at h
      have : x * (n / x) ≤ x * x := Nat.mul_le_mul_left x h
      omega
    nlinarith
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hx
    exact Nat.div_div_self hx.1.1 hn
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hx
    exact Nat.div_div_self hx.1.1 hn

theorem d_split (n : ℕ) (hn : n ≠ 0) :
    d n = 2 * (n.divisors.filter (fun x => x * x < n)).card +
      (n.divisors.filter (fun x => x * x = n)).card := by
  unfold d
  have h1 := Finset.card_filter_add_card_filter_not (s := n.divisors)
    (fun x => x * x ≤ n)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := n.divisors.filter (fun x => x * x ≤ n)) (fun x => x * x < n)
  rw [Finset.filter_filter, Finset.filter_filter] at h2
  have e1 : n.divisors.filter (fun x => x * x ≤ n ∧ x * x < n) =
      n.divisors.filter (fun x => x * x < n) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨le_of_lt h, h⟩
  have e2 : n.divisors.filter (fun x => x * x ≤ n ∧ ¬ x * x < n) =
      n.divisors.filter (fun x => x * x = n) := by
    apply Finset.filter_congr
    intro x _
    omega
  rw [e1, e2] at h2
  have h3 := pair_card n hn
  omega

theorem mid_empty (n : ℕ) (hn : ¬ ∃ x, x * x = n) :
    (n.divisors.filter (fun x => x * x = n)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  exact hn ⟨x, hx⟩

theorem mid_sq (k : ℕ) (hk : 1 ≤ k) :
    ((k ^ 2).divisors.filter (fun x => x * x = k ^ 2)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨k, ?_⟩
  ext x
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨_, hx⟩ := h
    have : x * x = k * k := by rw [hx]; ring
    exact Nat.mul_self_inj.mp this
  · intro h
    rw [h]
    refine ⟨⟨Dvd.intro k (by ring), by positivity⟩, by ring⟩

theorem low_sq (k : ℕ) :
    ((k ^ 2).divisors.filter (fun x => x * x < k ^ 2)).card ≤ k - 1 := by
  calc ((k ^ 2).divisors.filter (fun x => x * x < k ^ 2)).card
      ≤ (Finset.Ico 1 k).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Nat.mem_divisors] at hx
        obtain ⟨⟨hd, hne⟩, hlt⟩ := hx
        simp only [Finset.mem_Ico]
        constructor
        · rcases Nat.eq_zero_or_pos x with h0 | h0
          · rw [h0, zero_dvd_iff] at hd
            exact absurd hd hne
          · exact h0
        · by_contra h
          push_neg at h
          have : k * k ≤ x * x := Nat.mul_le_mul h h
          have h2 : k ^ 2 = k * k := by ring
          omega
    _ = k - 1 := Nat.card_Ico 1 k

theorem no_square (k : ℕ) (hk : 1 ≤ k) : d (k ^ 2 + d (k ^ 2)) ≠ d (k ^ 2) := by
  have hk2 : k ^ 2 ≠ 0 := by positivity
  have hs := d_split (k ^ 2) hk2
  rw [mid_sq k hk] at hs
  have hl := low_sq k
  set y := k ^ 2 + d (k ^ 2) with hy
  have hy0 : y ≠ 0 := by omega
  have hnsq : ¬ ∃ x, x * x = y := by
    rintro ⟨x, hx⟩
    have hlow : k * k < x * x := by
      have : k ^ 2 = k * k := by ring
      omega
    have hhigh : x * x < (k + 1) * (k + 1) := by
      have : (k + 1) * (k + 1) = k ^ 2 + 2 * k + 1 := by ring
      omega
    have h1 : k < x := Nat.mul_self_lt_mul_self_iff.mp hlow
    have h2 : x < k + 1 := Nat.mul_self_lt_mul_self_iff.mp hhigh
    omega
  have hys := d_split y hy0
  rw [mid_empty y hnsq] at hys
  omega

theorem two_mul_d (k : ℕ) (hk : Odd k) : d (2 * k) = 2 * d k := by
  unfold d
  rw [Nat.Coprime.card_divisors_mul (Nat.coprime_two_left.mpr hk)]
  rw [Nat.Prime.divisors Nat.prime_two]
  rfl

theorem double (k : ℕ) (hk : Odd k) (h : d (k + d k) = d k) :
    d (2 * k + d (2 * k)) = d (2 * k) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd hk (by decide)
  have hnsq : ¬ ∃ x, x * x = k := by
    rintro ⟨x, hx⟩
    have hx1 : 1 ≤ x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · rw [h0] at hx
        omega
      · exact h0
    have := no_square x hx1
    have e : x ^ 2 = k := by rw [← hx]; ring
    rw [e] at this
    exact this h
  have hs := d_split k hk0
  rw [mid_empty k hnsq] at hs
  have hodd : Odd (k + d k) := by
    rw [hs]
    exact Odd.add_even hk (even_two_mul _)
  have e : 2 * k + d (2 * k) = 2 * (k + d k) := by
    rw [two_mul_d k hk]
    ring
  rw [e, two_mul_d _ hodd, two_mul_d k hk, h]

end K3D_a259934

theorem OMA.solution : type_of% @OMA.S_oeis_a259934_c2.main :=
  ⟨K3D_a259934.no_square, K3D_a259934.double⟩
