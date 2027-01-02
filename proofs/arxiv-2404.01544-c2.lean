import OMAStatements.S_arxiv_2404_01544_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2404_01544_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_01544_c2.main := by
  refine ⟨by norm_num,?_⟩
  intro u I T C R hr hc small pos first compare estimate t ht tt
  apply lt_of_not_ge
  intro big
  obtain ⟨r,rp,rt,hit,below⟩ := first t ht tt big
  have stop := le_trans rt tt
  let f := fun s => wt r * (u s)^2 / wt (r-s)
  have on : I r f ≤ 2*(2*R^2) := by
    apply compare r rp stop f (2*R^2) (by nlinarith [sq_nonneg R])
    intro s sp sr
    have s1 : 1 ≤ wt s := by unfold wt; nlinarith [sq_nonneg s]
    have s0 : 0 < wt s := lt_of_lt_of_le zero_lt_one s1
    have d0 : 0 < wt (r-s) := pow_pos (by linarith) 2
    have ur := pos s sp (le_trans sr stop)
    have us := mul_nonneg s0.le ur
    have b := mul_self_le_mul_self us (below s sp sr)
    have b' := mul_nonneg (sub_nonneg.mpr s1) (mul_nonneg s0.le (sq_nonneg (u s)))
    have ub : wt s * u s ^ 2 ≤ R^2 := by linarith only [b,b']
    have w : wt r ≤ 2*(wt s + wt (r-s)) := by
      unfold wt
      linarith only [sq_nonneg (r - 2*s),rp]
    have w0 : 0 ≤ wt r := sq_nonneg _
    have a := mul_le_mul_of_nonneg_left ub w0
    have z := mul_le_mul_of_nonneg_right w (sq_nonneg R)
    unfold f
    field_simp
    linarith only [a,z]
  have e : wt r * u r ≤ R/2 + C * I r f := estimate r rp stop
  linarith only [hit,e,mul_le_mul_of_nonneg_left on hc,mul_le_mul_of_nonneg_right small hr.le,hr]
