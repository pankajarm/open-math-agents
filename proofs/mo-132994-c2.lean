import OMAStatements.S_mo_132994_c2
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_132994_c2

open Finset

private theorem dropSum (p k : ℕ) (hp : 0 < p) (D : ℕ) (w a : ℕ → ℂ)
    (hw : ∀ d, w (p*d) = w p * w d) :
    ∑ d ∈ (p*k).divisors.filter (fun d => p ∣ d), term D w a (p*k) d =
    w p * ∑ d ∈ k.divisors, term D w a k d := by
  have him : (p*k).divisors.filter (fun d => p ∣ d) =
      k.divisors.image (fun d => p*d) := by
    ext d
    rw [mem_filter, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,hn⟩,e,rfl⟩
      exact ⟨e, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp).mp hd,
        fun h => hn (by simp [h])⟩,rfl⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp he
      exact ⟨⟨mul_dvd_mul_left p hd, mul_ne_zero hp.ne' hk⟩, dvd_mul_right _ _⟩
  rw [him, sum_image, mul_sum]
  · apply sum_congr rfl
    intro d _
    rw [term, term, hw, Nat.mul_div_mul_left _ _ hp, mul_assoc]
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h

theorem OMA.solution : type_of% @OMA.S_mo_132994_c2.main := by
  intro p hp D w a L c hw
  constructor
  · intro h
    have e := h 0
    simp [away,old] at e
    rw [e]
    ring
  · intro h n
    by_cases hn : n = 0
    · subst n
      simp [away,old,h]
      ring
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk : k ≠ 0 := fun h => hn (by simp [h])
      simp only [away,old,if_neg hn,if_pos (dvd_mul_right p k),
        Nat.mul_div_cancel_left _ hp,if_neg hk]
      rw [← dropSum p k hp D w a hw, eq_sub_iff_add_eq, add_comm]
      exact sum_filter_add_sum_filter_not _ _ _
    · have hfilter : n.divisors.filter (fun d => ¬ p ∣ d) = n.divisors := by
        apply filter_true_of_mem
        intro d hm h
        exact hd (h.trans (Nat.mem_divisors.mp hm).1)
      simp [away,old,hn,hd,hfilter]
