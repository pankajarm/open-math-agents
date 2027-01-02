import OMAStatements.S_mo_156594_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_156594_c2

theorem OMA.solution : type_of% @OMA.S_mo_156594_c2.main := by
  intro A B C hind s hs
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := h 1 0 (Or.inl one_ne_zero)
    obtain ⟨c,_,hc⟩ := h 0 1 (Or.inr one_ne_zero)
    obtain ⟨t,ht,hu⟩ := h 1 1 (Or.inl one_ne_zero)
    obtain ⟨d,_,hd⟩ := h 1 (-1) (Or.inl one_ne_zero)
    simp [sigma,conic,hs] at ha hc hu hd
    have e := hind (2*c-t-d) (s*(d-t)) (2*a-t-d) (by
      intro i
      linear_combination hu i + hd i - 2*(ha i) - 2*(hc i))
    have hst : s ≠ 0 := by
      intro hz
      simp [hz] at hs
    have hdt := sub_eq_zero.mp ((mul_eq_zero.mp e.2.1).resolve_left hst)
    have hct : c = t := by
      have e1 := e.1
      rw [hdt] at e1
      apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by simp)
      linear_combination e1
    have hat : a = t := by
      have e3 := e.2.2
      rw [hdt] at e3
      apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by simp)
      linear_combination e3
    subst a
    subst c
    refine ⟨t, ht, fun i => ⟨ha i, ?_, hc i⟩⟩
    change starRingEnd ℂ (B (swap i)) = t*s*B i
    linear_combination hu i - ha i - hc i
  · rintro ⟨t,ht,h⟩ u v _
    refine ⟨t,ht,fun i => ?_⟩
    rcases h i with ⟨ha,hb,hc⟩
    unfold sigma at ha hb hc ⊢
    simp only [conic, star_add, star_mul, star_pow, ha, hb, hc, mul_pow, hs]
    ring
