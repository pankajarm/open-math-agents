import OMAStatements.S_erdos_432_c2
import Mathlib

open scoped Pointwise

namespace V4_erdos432

theorem two_le {A B : Set ℕ} (hA : 0 ∉ A) (hB : 0 ∉ B) {n : ℕ} (hn : n ∈ A + B) : 2 ≤ n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hn
  have h1 : a ≠ 0 := fun h => hA (h ▸ ha)
  have h2 : b ≠ 0 := fun h => hB (h ▸ hb)
  omega

end V4_erdos432

theorem OMA.solution : type_of% @OMA.S_erdos_432_c2.main := by
  intro A B hA hB hcop x
  unfold OMA.S_erdos_432_c2.S
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn Nat.minFac
  · intro n hn
    have h2 := V4_erdos432.two_le hA hB hn.1
    have hx : n ≤ x := hn.2.2
    simp only [Nat.primesLE, Nat.primesBelow, Finset.coe_filter, Finset.mem_range]
    exact ⟨by have := Nat.minFac_le (by omega : 0 < n); omega, Nat.minFac_prime (by omega)⟩
  · intro m hm n hn hmn
    by_contra hne
    have hc := hcop hm.1 hn.1 hne
    have hm2 := V4_erdos432.two_le hA hB hm.1
    have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have h1 : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have h2 : Nat.minFac m ∣ n := hmn ▸ Nat.minFac_dvd n
    have := Nat.dvd_one.mp ((Nat.dvd_gcd h1 h2).trans hc.gcd_eq_one.dvd)
    exact hp.one_lt.ne' this
