import OMAStatements.S_mo_89799_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_89799_c2

theorem OMA.solution : type_of% @OMA.S_mo_89799_c2.main := by
  intro K _ q hq
  have ny (x y : K) (h : moving q x y) : y ≠ 0 := by
    rintro rfl
    exact h (by simp [zero_pow (by omega : q ≠ 0)])
  have ratio (x y : K) (hy : y ≠ 0) : moving q x y ↔ (x/y)^q - x/y ≠ 0 := by
    rw [moving,sub_ne_zero,div_pow,Ne,Ne,div_eq_div_iff (pow_ne_zero _ hy) hy]
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    constructor
    · intro h
      have hy := ny x y h
      have hu := (ratio x y hy).mp h
      refine ⟨hy, ⟨x/y, ((x/y)^q - x/y)⁻¹⟩, ⟨mul_inv_cancel₀ hu,(div_mul_cancel₀ x hy).symm⟩,?_⟩
      rintro ⟨t,u⟩ ⟨ht,he⟩
      have e : t = x/y := (eq_div_iff hy).mpr he.symm
      subst t
      change ((x/y)^q - x/y) * u = 1 at ht
      exact Prod.ext rfl (mul_left_cancel₀ hu (ht.trans (mul_inv_cancel₀ hu).symm))
    · rintro ⟨hy,⟨t,u⟩,⟨ht,he⟩,_⟩
      apply (ratio x y hy).mpr
      have e : x/y = t := (div_eq_iff hy).mpr he
      rw [e]
      exact left_ne_zero_of_mul_eq_one ht
  · rintro ⟨t,u⟩ h
    apply (ratio t 1 one_ne_zero).mpr
    rw [div_one]
    exact left_ne_zero_of_mul_eq_one h
  · intro x y z w h k
    have hy := ny x y h
    have hw := ny z w k
    rw [div_eq_div_iff hy hw]
    constructor
    · intro he
      refine ⟨w/y,div_ne_zero hw hy,?_,(div_mul_cancel₀ _ hy).symm⟩
      field_simp
      <;> simpa [mul_comm] using he.symm
    · rintro ⟨c,_,rfl,rfl⟩
      ring
  · let T : RatFunc K := RatFunc.X
    have hn : T^q - T ≠ 0 := by
      intro h
      apply RatFunc.transcendental_X (K := K)
      refine ⟨(Polynomial.X : Polynomial K)^q - Polynomial.X,?_,?_⟩
      · intro hz
        have eq := congrArg Polynomial.natDegree (sub_eq_zero.mp hz)
        simp at eq
        omega
      · simpa [T] using h
    refine ⟨(T^q - T)⁻¹, mul_inv_cancel₀ hn, top_unique ?_⟩
    rw [← RatFunc.adjoin_X (K := K)]
    exact IntermediateField.adjoin.mono _ _ _ (by simp)
