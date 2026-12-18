import OMAStatements.S_mo_164682
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_164682_genus_small (u : Nat) (hu : u ≤ 4) :
    OMA.S_mo_164682.genusX0Pow2 u = 0 := by
  interval_cases u <;> decide

theorem OMA.helper_164682_genus_five : OMA.S_mo_164682.genusX0Pow2 5 = 1 := by
  decide

theorem OMA.helper_164682_four (α p : Nat) (b : Int) :
    (4 : Int) ∣ 2^(α+1)*b^(p+1) ↔ (α ≠ 0 ∨ 2 ∣ b) := by
  rcases Nat.eq_zero_or_pos α with h | h
  · subst h
    have e : (2 : Int)^(0+1) * b^(p+1) = 2 * b^(p+1) := by ring
    rw [e]
    have e4 : (4 : Int) = 2 * 2 := by norm_num
    rw [e4, mul_dvd_mul_iff_left (by norm_num : (2:Int) ≠ 0),
      Int.prime_two.dvd_pow_iff_dvd (by omega)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, α = m + 1 := ⟨α - 1, by omega⟩
    have e : (2 : Int)^(m+1+1) * b^(p+1) = 4 * (2^m * b^(p+1)) := by ring
    rw [e]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_164682.main := by
  intro p α t a b c hac heq ht hiff
  have key : t = 5 ↔ α = 0 ∧ ¬ 2 ∣ a*b*c := by
    rw [OMA.helper_164682_four] at hiff
    constructor
    · intro h5
      subst h5
      have hn : ¬ (α ≠ 0 ∨ 2 ∣ b) := fun h => by have := hiff.mpr h; omega
      push Not at hn
      obtain ⟨hα, hb⟩ := hn
      subst hα
      refine ⟨rfl, ?_⟩
      have hsum : (2:Int) ∣ a^(p+1) + c^(p+1) := ⟨-(b^(p+1)), by linear_combination heq⟩
      have hev : Even (a^(p+1) + c^(p+1)) := even_iff_two_dvd.mpr hsum
      rw [Int.even_add, Int.even_pow, Int.even_pow] at hev
      simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, and_true] at hev
      rw [even_iff_two_dvd, even_iff_two_dvd] at hev
      intro hd
      rcases Int.prime_two.dvd_mul.mp hd with hd | hd
      · rcases Int.prime_two.dvd_mul.mp hd with hd | hd
        · exact hac ⟨hd, hev.mp hd⟩
        · exact hb hd
      · exact hac ⟨hev.mpr hd, hd⟩
    · rintro ⟨hα, hd⟩
      have hb : ¬ 2 ∣ b := fun h => hd (Dvd.dvd.mul_right (Dvd.dvd.mul_left h a) c)
      have h3 : ¬ t ≤ 3 := fun h => by
        rcases hiff.mp h with h | h
        · exact h hα
        · exact hb h
      omega
  refine ⟨key, ?_⟩
  rw [← key]
  constructor
  · rintro ⟨u, hu, hg⟩
    by_contra h5
    have : u ≤ 4 := by omega
    rw [OMA.helper_164682_genus_small u this] at hg
    exact lt_irrefl _ hg
  · intro h5
    exact ⟨5, by omega, by rw [OMA.helper_164682_genus_five]; norm_num⟩
