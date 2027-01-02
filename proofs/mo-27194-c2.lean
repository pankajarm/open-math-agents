import OMAStatements.S_mo_27194_c2
import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Units.Basic

open OMA.S_mo_27194_c2

theorem OMA.solution : type_of% @OMA.S_mo_27194_c2.main := by
  intro R _ k u v
  have criterion (x : Int → R) (hx : finiteRow x) :
      boundary k x ↔ ∀ i, k < i → i < 0 → x i = 0 := by
    constructor
    · rintro ⟨a,b,_,_,ha,hb,h⟩ i hi hi'
      rw [h,ha i hi',hb i hi,sub_self]
    · intro hz
      obtain ⟨l,h,fin⟩ := hx
      refine ⟨fun i => if i < 0 then 0 else x i,
        fun i => if i < 0 then -x i else 0,
        ⟨l,h,?_⟩,⟨l,h,?_⟩,?_,?_,?_⟩
      · intro i e
        simp [fin i e]
      · intro i e
        simp [fin i e]
      · intro i e
        simp [e]
      · intro i e
        by_cases t : i < 0
        · simp [t,hz i e t]
        · simp [t]
      · intro i
        by_cases t : i < 0 <;> simp [t]
  refine ⟨?_,fun i => by omega,?_⟩
  · intro x hx
    have hy : finiteRow (fun i => (weight u v k i : R) * x i) := by
      obtain ⟨l,h,fin⟩ := hx
      exact ⟨l,h,fun i e => by simp [fin i e]⟩
    refine ⟨criterion x hx,?_⟩
    rw [criterion _ hy,criterion _ hx]
    constructor
    · intro hz i hi ht
      have e := congrArg (fun z : R => (↑(weight u v k i)⁻¹ : R) * z) (hz i hi ht)
      simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] using e
    · intro hz i hi ht
      rw [hz i hi ht,mul_zero]
  · intro i
    unfold weight
    rw [mul_mul_mul_comm,← zpow_add,← zpow_add]
    rw [show i+(-1-i) = -1 by omega,
        show k-i+(-k-2-(-1-i)) = -1 by omega]
    simp [mul_comm]
