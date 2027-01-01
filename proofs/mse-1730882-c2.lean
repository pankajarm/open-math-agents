import OMAStatements.S_mse_1730882_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mse_1730882_c2

theorem OMA.solution : type_of% @OMA.S_mse_1730882_c2.main := by
  intro F _ q fr hq hf
  have add (x y : F) : (x+y)^q = x^q + y^q := by rw [← hf,← hf,← hf,map_add]
  have powers (u : F) : u^q = u^(q-1)*u := by
    conv => lhs; rw [show q = (q-1)+1 by omega,pow_succ]
  refine ⟨?_,?_,?_,?_,⟨?_,?_⟩,?_⟩
  · intro a
    constructor
    · intro h
      have h0 := h (some 0)
      simp [shift,cover,zero_pow (show q ≠ 0 by omega),sub_eq_zero] at h0
      exact h0
    · intro ha x
      cases x with
      | none => rfl
      | some x =>
        change some ((x+a)^q - (x+a)) = some (x^q-x)
        rw [add,ha]
        congr 1
        ring
  · intro x y
    change some (x^q-x) = some (y^q-y) ↔ _
    constructor
    · intro h
      have he := Option.some.inj h
      refine ⟨y-x,⟨?_,?_⟩,?_⟩
      · rw [← hf,map_sub,hf,hf]
        linear_combination -he
      · change some (x+(y-x)) = some y
        congr 1
        ring
      · rintro a ⟨_,ha⟩
        have e : x+a = y := Option.some.inj ha
        linear_combination e
    · rintro ⟨a,⟨ha,h⟩,_⟩
      have e : x+a = y := Option.some.inj h
      rw [← e,add,ha]
      congr 1
      ring
  · intro z
    cases z <;> simp [cover]
  · intro a ha z
    cases z <;> simp [shift,ha]
  · simp [zero_pow (show q-1 ≠ 0 by omega)]
  · intro u hu
    have hd : (u⁻¹)^q-u⁻¹ = (1-u^(q-1))/u^q := by
      apply (eq_div_iff (pow_ne_zero q hu)).2
      rw [inv_pow,sub_mul,inv_mul_cancel₀ (pow_ne_zero q hu),powers u]
      field_simp
    rw [hd,inv_div,liftInv]
  · intro a ha
    refine ⟨by simp [ha],?_,?_⟩
    · intro u hu
      rw [show u⁻¹+a = (1+a*u)/u by field_simp,inv_div,transInv]
    · intro u hu
      unfold transInv
      rw [← mul_div_assoc,sub_eq_iff_eq_add,div_eq_iff hu,add_mul,div_mul_cancel₀ _ hu]
      ring
