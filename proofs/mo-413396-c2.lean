import OMAStatements.S_mo_413396_c2
import Mathlib

namespace MO413396C2

open OMA.S_mo_413396_c2

theorem step (s : Finset ℕ) (h : ∀ q ∈ s, Nat.Prime q) :
    Nat.Prime (Nat.minFac (s.prod id + 1)) ∧ Nat.minFac (s.prod id + 1) ∉ s := by
  have hpos : 0 < s.prod id := Finset.prod_pos (fun q hq => (h q hq).pos)
  have hp : Nat.Prime (Nat.minFac (s.prod id + 1)) := Nat.minFac_prime (by omega)
  refine ⟨hp, fun hmem => ?_⟩
  have h1 : Nat.minFac (s.prod id + 1) ∣ s.prod id := Finset.dvd_prod_of_mem id hmem
  have h2 : Nat.minFac (s.prod id + 1) ∣ s.prod id + 1 := Nat.minFac_dvd _
  have h3 : Nat.minFac (s.prod id + 1) ∣ 1 := (Nat.dvd_add_right h1).1 h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h3)

theorem allPrime (seed : Finset ℕ) (h : ∀ q ∈ seed, Nat.Prime q) :
    ∀ n, ∀ q ∈ primeSetAt seed n, Nat.Prime q := by
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro q hq
    simp only [primeSetAt, Finset.mem_insert] at hq
    rcases hq with rfl | hq
    · exact (step _ ih).1
    · exact ih q hq

theorem two_mem (seed : Finset ℕ) (h : ∀ q ∈ seed, Nat.Prime q) : 2 ∈ primeSetAt seed 1 := by
  simp only [primeSetAt, Finset.mem_insert]
  by_cases h2 : 2 ∈ seed
  · exact Or.inr h2
  · left
    have hnd : ¬ 2 ∣ seed.prod id := by
      intro hd
      obtain ⟨a, ha, had⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 hd
      have : 2 = a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (h a ha)).1 had
      exact h2 (this ▸ ha)
    have : 2 ∣ seed.prod id + 1 := by omega
    exact ((Nat.minFac_eq_two_iff _).2 this).symm

end MO413396C2

theorem OMA.solution : type_of% @OMA.S_mo_413396_c2.main := by
  intro seed h
  have hall := MO413396C2.allPrime seed h
  refine ⟨hall, fun n => ?_, MO413396C2.two_mem seed h⟩
  refine ⟨(MO413396C2.step _ (hall n)).2, ?_⟩
  induction n with
  | zero => simp [OMA.S_mo_413396_c2.primeSetAt]
  | succ n ih =>
    simp only [OMA.S_mo_413396_c2.primeSetAt]
    rw [Finset.card_insert_of_notMem (MO413396C2.step _ (hall n)).2, ih]
    ring
