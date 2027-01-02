import OMAStatements.S_mo_236043_c2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_236043_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_236043_c2.main := by
  intro d
  have recu (n : ℕ) (v : ℂ) : row d (n+1) v =
      (mid d v + 1) + v^(d+1)*row d n v := by
    unfold row mid
    rw [show (d+1)*(n+1)+1=(d+1)+((d+1)*n+1) by ring, sum_range_add]
    congr 1
    · rw [sum_range_succ']
      simp
    · simp [pow_add,mul_sum]
  have zeros (u v : ℂ) (h : regular d u v) :
      sigma d u v = 0 ↔ mid d v ≠ 0 ∧ u = -1 / mid d v := by
    unfold sigma
    rw [div_eq_zero_iff]
    constructor
    · intro he
      have e := he.resolve_right h
      have m : mid d v ≠ 0 := by
        intro h0
        simp [h0] at e
      refine ⟨m,(eq_div_iff m).mpr ?_⟩
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
    · rintro ⟨m,rfl⟩
      left
      rw [div_mul_cancel₀ _ m, add_neg_cancel]
  refine ⟨?_,zeros,?_,?_⟩
  · intro v
    have r : row d 0 v = 1 := by simp [row]
    refine ⟨r,?_,?_⟩
    · rw [recu 0 v, r]
      ring
    · intro n
      rw [recu (n+1) v, recu n v]
      ring
  · have md : mid d 1 = (d : ℂ) := by simp [mid]
    constructor
    · rintro ⟨u,_,h,e⟩ he
      exact ((zeros u 1 h).mp e).1 (by rw [md,he,Nat.cast_zero])
    · intro hd
      have dn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      have h : 1 - -1 / (d : ℂ) ≠ 0 := by
        intro he
        have e := (eq_div_iff dn).mp (sub_eq_zero.mp he)
        have ne : (d : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
        apply ne
        rw [one_mul] at e
        rw [e, neg_add_cancel]
      have hr : regular d (-1 / (d:ℂ)) 1 := by
        unfold regular
        rw [one_pow,mul_one]
        exact mul_ne_zero h h
      exact ⟨_,div_ne_zero (neg_ne_zero.mpr one_ne_zero) dn,hr,(zeros _ _ hr).mpr
        ⟨by rwa [md],by rw [md]⟩⟩
  · rintro rfl u v h he
    exact ((zeros _ _ h).mp he).1 (by simp [mid])
