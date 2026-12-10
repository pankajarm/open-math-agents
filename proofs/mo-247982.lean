import OMAStatements.S_mo_247982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  simp only
  by_cases h2 : p = 2
  · subst h2
    simp only [if_true]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩, 3, by norm_num, le_refl _, by norm_num, by norm_num⟩
    rintro k ⟨hk, d, hd1, hd2, hdd⟩
    by_contra hlt
    push Not at hlt
    interval_cases k
    · interval_cases d <;> simp_all
    · have : d ≤ 5 := Nat.le_of_dvd (by norm_num) hdd
      interval_cases d <;> simp_all
  · simp only [h2, if_false]
    have hodd : Odd p := hp.odd_of_ne_two h2
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have hdv : 2 ∣ p + 1 := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hdv' : 2 ∣ p ^ 1 + 1 := by rw [pow_one]; exact hdv
    have hlt : 2 < p ^ 1 + 1 := by rw [pow_one]; omega
    refine ⟨⟨⟨by norm_num, 2, by norm_num, hlt, hdv'⟩, ?_⟩, 2, by norm_num, by norm_num, hlt, hdv'⟩
    rintro k ⟨hk, _⟩
    exact hk
