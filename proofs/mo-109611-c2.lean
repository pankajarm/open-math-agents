import OMAStatements.S_mo_109611_c2
import Mathlib

namespace W2_109611

open OMA.S_mo_109611_c2

/-- A prime dividing `n` exactly once has multiplicity one in `n`. -/
lemma factorization_eq_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h1 : p ∣ n)
    (h2 : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hle : 1 ≤ n.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn]
    simpa using h1
  have hlt : ¬ 2 ≤ n.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn]
    exact h2
  omega

lemma card_ne_zero (G : Type) [Group G] [Finite G] : Nat.card G ≠ 0 := Nat.card_pos.ne'

/-- The key step: a Sylow `p`-subgroup for a prime dividing `|G|` exactly once has order `p`. -/
lemma sylow_card_eq (G : Type) [Group G] [Finite G] (p : ℕ) (hp : p.Prime)
    (h1 : p ∣ Nat.card G) (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    letI : Fact p.Prime := ⟨hp⟩
    ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p := by
  letI : Fact p.Prime := ⟨hp⟩
  intro P
  have := P.card_eq_multiplicity
  rw [factorization_eq_one (card_ne_zero G) hp h1 h2, pow_one] at this
  exact this

end W2_109611

open W2_109611 OMA.S_mo_109611_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_109611_c2.main := by
  intro G _ _
  have hmain : ∀ (p : ℕ) (hp : p.Prime), p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
      AllSylowCyclicOfOrderP G p hp := by
    intro p hp h1 h2
    letI : Fact p.Prime := ⟨hp⟩
    intro P
    have hcard : Nat.card (P : Subgroup G) = p := sylow_card_eq G p hp h1 h2 P
    exact ⟨isCyclic_of_prime_card hcard, hcard⟩
  have htriv : ∀ (p : ℕ) (hp : p.Prime), ¬ p ∣ Nat.card G → HasCyclicSylow G p hp := by
    intro p hp hnd
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    refine ⟨P, ?_⟩
    have hc : Nat.card (P : Subgroup G) = 1 := by
      have := P.card_eq_multiplicity
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero] at this
      exact this
    have : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.mp hc).1
    exact isCyclic_of_subsingleton
  refine ⟨?_, ?_, ?_, htriv⟩
  · intro p hp h1 h2
    refine ⟨hmain p hp h1 h2, ?_⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨P, (hmain p hp h1 h2 P).1⟩
  · intro hsq p hp h1
    refine hmain p hp h1 ?_
    intro hdvd
    have hu : IsUnit p := hsq p (by simpa [pow_two] using hdvd)
    rw [Nat.isUnit_iff] at hu
    exact hp.ne_one hu
  · intro hno p hp h1
    by_contra h2
    refine hno p hp h1 ?_
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    exact ⟨P, (hmain p hp h1 h2 P).1⟩
