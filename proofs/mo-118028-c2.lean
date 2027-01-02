import OMAStatements.S_mo_118028_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_118028_c2

theorem OMA.solution : type_of% @OMA.S_mo_118028_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨ht, h, hn⟩
      obtain ⟨a, v, w, b, t, c, d, r, s⟩ := x
      have hv := congrArg M.x11 h
      have hw := congrArg M.x23 h
      have hr := congrArg M.x31 h
      have ht' := congrArg M.x21 h
      simp [mul, subE, f] at hv hw hr ht'
      have hvx := sub_eq_zero.mp hv.symm
      subst v
      subst w
      subst r
      subst t
      change a + a + s = 0 at ht
      have hs : s = -2*a := by linear_combination ht
      subst s
      have hb := congrArg M.x12 hn
      have hd := congrArg M.x33 hn
      simp only [mul, zeroM] at hb hd
      have hb' : b = -3*a^2 := by linear_combination hb
      subst b
      exact ⟨a, c, d, by linear_combination hd, rfl⟩
    · rintro ⟨a, c, d, hd, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [normal]
        ring
      · simp [mul, subE, f, normal]
      · simp only [mul, normal, zeroM, M.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals first | ring1 | linear_combination hd
  · intro a c d u v w h
    exact ⟨congrArg M.x11 h, congrArg M.x23 h, congrArg M.x31 h⟩
  · intro a c d
    constructor
    · rintro ⟨h, hd, hc⟩
      have ha : a^2 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
      rw [pow_two] at ha
      exact ⟨(mul_eq_zero.mp ha).elim id id, hc, hd⟩
    · rintro ⟨rfl, rfl, rfl⟩
      simp
