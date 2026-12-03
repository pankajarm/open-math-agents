import OMAStatements.S_oeis_a048669
import Mathlib

theorem OMA.W216.ex (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a048669.HasCoprimeInEveryInterval n n := by
  intro i
  refine ⟨((1 - i) % (n : ℤ)).toNat, ?_, ?_⟩
  · have h1 := Int.emod_nonneg (1 - i) (by omega : (n : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (1 - i) (by omega : (0 : ℤ) < n)
    omega
  · have h1 := Int.emod_nonneg (1 - i) (by omega : (n : ℤ) ≠ 0)
    have hc : ((i + (((1 - i) % (n : ℤ)).toNat : ℕ) : ℤ)) % (n : ℤ) = 1 % (n : ℤ) := by
      rw [Int.toNat_of_nonneg h1]
      rw [Int.add_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.add_emod]
      congr 1; ring
    have : Int.gcd (i + (((1 - i) % (n : ℤ)).toNat : ℕ)) n = 1 := by
      rw [← Int.gcd_emod, hc]
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [Int.emod_eq_of_lt (by norm_num) (by omega)]
        simp [Int.gcd]
      · have : n = 1 := by omega
        subst this; simp
    simpa [Int.gcd, Nat.Coprime] using this

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  have hex : ∀ n : {n : ℕ // 1 ≤ n}, ∃ m, OMA.S_oeis_a048669.HasCoprimeInEveryInterval n.1 m :=
    fun n => ⟨n.1, OMA.W216.ex n.1 n.2⟩
  refine ⟨fun n => Nat.find (hex n), fun n => ⟨Nat.find_spec (hex n), fun m hm => Nat.find_min (hex n) hm⟩, ?_⟩
  intro g hg
  funext n
  apply le_antisymm
  · by_contra h
    exact (hg n).2 _ (not_le.mp h) (Nat.find_spec (hex n))
  · exact Nat.find_min' (hex n) (hg n).1
