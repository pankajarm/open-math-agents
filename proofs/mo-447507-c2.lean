import OMAStatements.S_mo_447507_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_447507_c2

variable {K : Type} [Field K]

private theorem zeros (L : List K) :
    (leftProd L = 0 ↔ 1 ∈ L) ∧ (rightProd L = 0 ↔ 0 ∈ L) := by
  induction L with
  | nil => simp [leftProd,rightProd]
  | cons x xs ih =>
    simp only [leftProd,rightProd,mul_eq_zero,ih.1,ih.2,sub_eq_zero,List.mem_cons]
    simp [eq_comm]

private def residue (A B u x : K) := A*(1-x)*(1-B*x)-u*B*x

private theorem compare (A B u x y : K) :
    x*residue A B u y - y*residue A B u x = A*(x-y)*(1-B*x*y) := by
  unfold residue
  ring

theorem OMA.solution : type_of% @OMA.S_mo_447507_c2.main := by
  intro K inst u hu L
  obtain ⟨ha,hb⟩ := zeros L
  refine ⟨?_,?_,?_⟩
  · intro hz x
    simp only [solves,hb.mpr hz,zero_mul,mul_zero,sub_zero,mul_one,mul_eq_zero,ha,sub_eq_zero]
    exact or_congr Iff.rfl eq_comm
  · intro hz ho x
    have hB : rightProd L ≠ 0 := mt hb.mp hz
    simp [solves,ha.mpr ho,mul_eq_zero,hB,hu,eq_comm]
  · intro _ ho x hx
    have hA : leftProd L ≠ 0 := mt ha.mp ho
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      simp [solves,hA] at hx
    refine ⟨hx0,?_⟩
    intro y
    have h := compare (leftProd L) (rightProd L) u x y
    have he : residue (leftProd L) (rightProd L) u x = 0 := sub_eq_zero.mpr hx
    rw [he,mul_zero,sub_zero] at h
    have e : solves u L y ↔ x * residue (leftProd L) (rightProd L) u y = 0 := by
      rw [mul_eq_zero,or_iff_right hx0]
      exact sub_eq_zero.symm
    rw [e,h]
    simp only [mul_eq_zero,sub_eq_zero,hA,false_or]
    exact or_congr eq_comm eq_comm
