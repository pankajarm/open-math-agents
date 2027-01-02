import OMAStatements.S_oeis_a241884_c2
import Mathlib

-- Problem, OEIS A241884, Librandi's conjecture refuted, with Israel's description of all
-- counterexamples and their infinitude.
-- Statement, statements/oeis-a241884-c2.lean (declaration OMA.S_oeis_a241884_c2.main)
-- Credit, conjunct (i) follows the merged parent disproof (credit record @PandaWill, PR #10771),
-- the counterexample n = 56 recorded by Robert Israel. Conjuncts (ii) and (iii) are new here.

namespace A241884c2Proof

open OMA.S_oeis_a241884_c2

/-- A number fails to be a term exactly when `n - 1` is prime or `n = p^2 + p` with `p` prime. -/
theorem not_term_iff (n : ℕ) (hn : 1 ≤ n) :
    ¬ IsTerm n ↔ (n - 1).Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2 + p := by
  constructor
  · intro h
    simp only [IsTerm, not_forall, not_not] at h
    obtain ⟨t, ht, p, hp, hpe⟩ := h
    obtain ⟨htn, -⟩ := Nat.mem_divisors.mp ht
    obtain ⟨m, rfl⟩ := htn
    have htpos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hmt : t < m := by
      by_contra hc
      rw [not_lt] at hc
      have : ((t * m : ℕ) : ℤ) - (t : ℤ) ^ 2 ≤ 0 := by
        push_cast
        nlinarith [(by exact_mod_cast hc : (m : ℤ) ≤ t), (by exact_mod_cast htpos.le : (0:ℤ) ≤ t)]
      linarith
    have hpn : p = t * (m - t) := by
      have : (p : ℤ) = ((t * (m - t) : ℕ) : ℤ) := by
        rw [← hpe]; push_cast [Nat.cast_sub hmt.le]; ring
      exact_mod_cast this
    rw [hpn] at hp
    rcases Nat.prime_mul_iff.mp hp with ⟨htp, h1⟩ | ⟨hmp, h1⟩
    · right
      refine ⟨t, htp, ?_⟩
      have : m = t + 1 := by omega
      subst this; ring
    · left
      subst h1
      simpa using hmp
  · rintro (h | ⟨p, hp, rfl⟩) hT
    · refine hT 1 (Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩) ⟨n - 1, h, ?_⟩
      push_cast [Nat.cast_sub hn]; ring
    · refine hT p (Nat.mem_divisors.mpr ⟨⟨p + 1, by ring⟩, by positivity⟩) ⟨p, hp, ?_⟩
      push_cast; ring

theorem part_i : ¬ (∀ n : ℕ, 1 ≤ n → (IsTerm n ↔ ¬ (n - 1).Prime)) := by
  intro h
  exact (h 56 (by decide)).2 (by decide) 7 (by decide) ⟨7, by decide, rfl⟩

theorem part_ii (n : ℕ) (hn : 1 ≤ n) :
    (¬ (n - 1).Prime ∧ ¬ IsTerm n) ↔
      ∃ p : ℕ, p.Prime ∧ n = p ^ 2 + p ∧ ¬ (p ^ 2 + p - 1).Prime := by
  rw [not_term_iff n hn]
  constructor
  · rintro ⟨h1, h | ⟨p, hp, rfl⟩⟩
    · exact absurd h h1
    · exact ⟨p, hp, rfl, h1⟩
  · rintro ⟨p, hp, rfl, h1⟩
    exact ⟨h1, Or.inr ⟨p, hp, rfl⟩⟩

theorem part_iii : {n : ℕ | 1 ≤ n ∧ ¬ (IsTerm n ↔ ¬ (n - 1).Prime)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + 2) (q := 5) (a := 2) (by norm_num) (by norm_num)
  have hp2 : 2 < p := by omega
  have hn : 1 ≤ p ^ 2 + p := by nlinarith
  have hnp : ¬ (p ^ 2 + p - 1).Prime := by
    have h5 : 5 ∣ p ^ 2 + p - 1 := by
      have hm : p % 5 = 2 := hmod
      have : (p ^ 2 + p - 1) % 5 = 0 := by
        have e : p = 5 * (p / 5) + 2 := by omega
        rw [e]; ring_nf; omega
      omega
    intro hpr
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h5
    have h9 : 9 ≤ p ^ 2 := by nlinarith
    omega
  refine ⟨p ^ 2 + p, ⟨hn, ?_⟩, by nlinarith⟩
  intro hiff
  have := (part_ii (p ^ 2 + p) hn).mpr ⟨p, hp, rfl, hnp⟩
  exact this.2 (hiff.mpr this.1)

end A241884c2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a241884_c2.main :=
  ⟨A241884c2Proof.part_i, A241884c2Proof.part_ii, A241884c2Proof.part_iii⟩
