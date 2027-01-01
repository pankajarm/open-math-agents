import OMAStatements.S_mo_343351_c2
import Mathlib

namespace W0_343351

open OMA.S_mo_343351_c2

lemma card_lt_of_lt {G : Type} [Group G] [Finite G] {L K : Subgroup G} (h : L < K) :
    Nat.card L < Nat.card K := by
  have hss : (L : Set G) ⊂ (K : Set G) := SetLike.coe_ssubset_coe.mpr h
  exact Set.ncard_lt_ncard hss (Set.toFinite _)

/-- A subgroup of order `1` or `p` (`p` prime) is cyclic. -/
lemma cyclic_of_card_le_prime {G : Type} [Group G] {p : ℕ} (hp : p.Prime) (H : Subgroup G)
    (h : Nat.card H = 1 ∨ Nat.card H = p) : IsCyclic H := by
  have : Fact p.Prime := ⟨hp⟩
  rcases h with h | h
  · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h).1
    exact isCyclic_of_subsingleton
  · exact isCyclic_of_prime_card h

/-- A cyclic group all of whose elements satisfy `x ^ p = 1` has order dividing `p`. -/
lemma card_dvd_of_exponent {G : Type} [Group G] [Finite G] {p : ℕ} (H : Subgroup G)
    (hcyc : IsCyclic H) (hexp : ∀ x : G, x ^ p = 1) : Nat.card H ∣ p := by
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord : orderOf g = Nat.card H := orderOf_eq_card_of_forall_mem_zpowers hg
  have hgp : g ^ p = 1 := by
    have : ((g : G)) ^ p = 1 := hexp _
    exact Subtype.ext (by simpa using this)
  have := orderOf_dvd_of_pow_eq_one hgp
  rwa [hord] at this

end W0_343351

theorem OMA.solution : type_of% @OMA.S_mo_343351_c2.main := by
  intro p hp G _ _ hcard
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have htop : Nat.card (⊤ : Subgroup G) = p ^ 3 := by
    rw [Subgroup.card_top, hcard]
  -- every subgroup has order a power of `p`, and a proper one a smaller power
  have hpow : ∀ (H K : Subgroup G), K < H → ∀ n : ℕ, Nat.card H = p ^ n →
      ∃ i : ℕ, i < n ∧ Nat.card K = p ^ i := by
    intro H K hKH n hn
    have hdvd : Nat.card K ∣ p ^ n := by
      rw [← hn]; exact Subgroup.card_dvd_of_le hKH.le
    obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    refine ⟨i, ?_, hci⟩
    have hlt := W0_343351.card_lt_of_lt hKH
    rw [hci, hn] at hlt
    exact (pow_lt_pow_iff_right₀ hp1).mp hlt
  have hsmall : ∀ (K : Subgroup G) (i : ℕ), i < 2 → Nat.card K = p ^ i → IsCyclic K := by
    intro K i hi hci
    refine W0_343351.cyclic_of_card_le_prime hp K ?_
    interval_cases i
    · left; simpa using hci
    · right; simpa using hci
  refine ⟨?_, ?_⟩
  · -- `CI ≤ 3` for every group of order `p ^ 3`
    right
    intro K hK
    obtain ⟨i, hi, hci⟩ := hpow ⊤ K hK 3 htop
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · exact Or.inl (hsmall K i h2 hci)
    · -- `i = 2`: all proper subgroups of `K` are cyclic
      right
      intro L hL
      have hi2 : i = 2 := by omega
      subst hi2
      obtain ⟨j, hj, hcj⟩ := hpow K L hL 2 hci
      exact Or.inl (hsmall L j hj hcj)
  · -- exponent `p` forbids `CI ≤ 2`
    intro hexp hci
    rcases hci with hcyc | hall
    · have hdvd := W0_343351.card_dvd_of_exponent (⊤ : Subgroup G) hcyc hexp
      rw [htop] at hdvd
      have hle : p ^ 3 ≤ p := Nat.le_of_dvd hp.pos hdvd
      have hlt : p ^ 1 < p ^ 3 := Nat.pow_lt_pow_right hp1 (by norm_num)
      simp only [pow_one] at hlt
      omega
    · obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 2)
        (by rw [hcard]; exact pow_dvd_pow p (by norm_num))
      have hKlt : K < ⊤ := by
        refine lt_of_le_of_ne le_top fun h => ?_
        rw [h, htop] at hK
        have h32 := Nat.pow_right_injective hp1 hK
        omega
      rcases hall K hKlt with hcyc | hno
      · have hdvd := W0_343351.card_dvd_of_exponent K hcyc hexp
        rw [hK] at hdvd
        have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
        have hlt : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp1 (by norm_num)
        simp only [pow_one] at hlt
        omega
      · have hbot : (⊥ : Subgroup G) < K := by
          refine bot_lt_iff_ne_bot.mpr fun h => ?_
          rw [h] at hK
          simp only [Subgroup.card_bot] at hK
          have h1 : p ^ 2 = 1 := hK.symm
          have hpp : p ^ 2 = p * p := by ring
          rw [hpp] at h1
          nlinarith [hp1]
        exact hno ⊥ hbot
