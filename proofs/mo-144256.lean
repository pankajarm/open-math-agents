import OMAStatements.S_mo_144256
import Mathlib
-- Credit: @pankajarm

open MatrixGroups

namespace OMA.X243w3_144256

theorem rank_ne_zero_even {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) ≠ 0 := by
  rw [ModularForm.rank_eq_one_add_rank_cuspForm hk hk2]
  intro h
  have := (add_eq_zero.mp h).1
  exact one_ne_zero this

theorem part_one (k : ℕ) (hk : 0 < k) :
    0 < (k : ℚ) / 24 ∧
      (Module.rank ℂ (ModularForm 𝒮ℒ (k : ℤ)) = 0 ↔ k = 2 ∨ Odd k) ∧
      Module.rank ℂ (ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) ≠ 0 := by
  refine ⟨by positivity, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rcases Nat.even_or_odd k with he | ho
    · by_contra hc
      push Not at hc
      have h3 : 3 ≤ k := by
        obtain ⟨r, rfl⟩ := he
        omega
      exact rank_ne_zero_even h3 he h
    · exact Or.inr ho
  · rcases h with rfl | ho
    · exact ModularForm.levelOne_weight_two_rank_zero
    · exact ModularForm.levelOne_odd_weight_rank_zero (by exact_mod_cast ho.natCast)
  · exact rank_ne_zero_even (by omega) ⟨6 * k, by ring⟩

theorem part_two (n : ℕ) (m a : Fin n → ℕ) (ha : ∀ i, 1 ≤ a i ∧ a i ≤ 6)
    (hpos : 0 < ∑ i, (m i : ℚ) / (a i : ℚ)) : 1 / 6 ≤ ∑ i, (m i : ℚ) / (a i : ℚ) := by
  obtain ⟨i, hm⟩ : ∃ i, 1 ≤ m i := by
    by_contra hc
    push Not at hc
    have : ∀ j, m j = 0 := fun j => by have := hc j; omega
    simp [this] at hpos
  have ha1 : (1 : ℚ) ≤ a i := by exact_mod_cast (ha i).1
  have ha6 : (a i : ℚ) ≤ 6 := by exact_mod_cast (ha i).2
  have hm1 : (1 : ℚ) ≤ m i := by exact_mod_cast hm
  have hterm : 1 / 6 ≤ (m i : ℚ) / (a i : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  calc (1 : ℚ) / 6 ≤ (m i : ℚ) / (a i : ℚ) := hterm
    _ ≤ ∑ j, (m j : ℚ) / (a j : ℚ) :=
      Finset.single_le_sum (f := fun j => (m j : ℚ) / (a j : ℚ))
        (fun j _ => by positivity) (Finset.mem_univ i)

end OMA.X243w3_144256

theorem OMA.solution : type_of% @OMA.S_mo_144256.main :=
  ⟨fun k hk => OMA.X243w3_144256.part_one k hk,
   fun n m a ha => OMA.X243w3_144256.part_two n m a ha⟩
