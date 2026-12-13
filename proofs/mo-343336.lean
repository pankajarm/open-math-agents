import OMAStatements.S_mo_343336
import Mathlib
-- Credit: @pankajarm

open Classical in
noncomputable def OMA.x217_val (k : Type*) [Field k] (f : RatFunc k) : WithTop ℤ :=
  if f = 0 then ⊤ else ((-RatFunc.intDegree f : ℤ) : WithTop ℤ)

theorem OMA.x217_val_ne {k : Type*} [Field k] {f : RatFunc k} (hf : f ≠ 0) :
    OMA.x217_val k f = ((-RatFunc.intDegree f : ℤ) : WithTop ℤ) := by
  unfold OMA.x217_val; rw [if_neg hf]

theorem OMA.x217_val_zero {k : Type*} [Field k] : OMA.x217_val k 0 = ⊤ := by
  unfold OMA.x217_val; rw [if_pos rfl]

theorem OMA.solution : type_of% @OMA.S_mo_343336.main := by
  intro k _
  refine ⟨OMA.x217_val k, ?_, ?_, ?_, ?_⟩
  · intro f
    by_cases hf : f = 0
    · subst hf; simp [OMA.x217_val_zero]
    · rw [OMA.x217_val_ne hf]; simp [hf]
  · intro f g
    by_cases hf : f = 0
    · subst hf; rw [zero_mul, OMA.x217_val_zero, WithTop.top_add]
    by_cases hg : g = 0
    · subst hg; rw [mul_zero, OMA.x217_val_zero, WithTop.add_top]
    rw [OMA.x217_val_ne hf, OMA.x217_val_ne hg, OMA.x217_val_ne (mul_ne_zero hf hg),
      RatFunc.intDegree_mul hf hg, ← WithTop.coe_add]
    congr 1; ring
  · intro f g
    by_cases hfg : f + g = 0
    · rw [hfg, OMA.x217_val_zero]; exact le_top
    by_cases hf : f = 0
    · subst hf; rw [zero_add]; exact min_le_right _ _
    by_cases hg : g = 0
    · subst hg; rw [add_zero]; exact min_le_left _ _
    rw [OMA.x217_val_ne hf, OMA.x217_val_ne hg, OMA.x217_val_ne hfg, ← WithTop.coe_min,
      WithTop.coe_le_coe]
    have := RatFunc.intDegree_add_le hg hfg
    rw [le_max_iff] at this
    rw [min_le_iff]
    omega
  · intro u w hu hw
    have hu' : algebraMap (Polynomial k) (RatFunc k) u ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hu
    have hw' : algebraMap (Polynomial k) (RatFunc k) w ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hw
    rw [OMA.x217_val_ne (div_ne_zero hu' hw'), RatFunc.intDegree_div hu' hw',
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    congr 1; ring
