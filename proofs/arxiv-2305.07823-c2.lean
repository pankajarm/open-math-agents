import OMAStatements.S_arxiv_2305_07823_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2305_07823_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_07823_c2.main := by
  intro r b h c u v D E U V hr hb hh profiles mono first second peak touch cross
  have rp : 0 < r := by linarith
  have gain (t : ℝ) : 0 < b*u t*(1-v t) :=
    mul_pos (mul_pos hb (profiles t).1) (sub_pos.mpr (profiles t).2.2.2)
  have cp : 0 < c := by
    obtain ⟨t,et,vt⟩ := peak
    apply lt_of_not_ge
    intro bad
    have neg := mul_nonpos_of_nonpos_of_nonneg bad et.le
    linarith only [second t,gain t,neg,vt]
  have upper : c < 2 := by
    apply lt_of_not_ge
    intro big
    obtain ⟨t,dt,ut⟩ := touch big
    have step := first t
    rw [dt] at step
    have pos := (profiles t).1
    have rv := mul_lt_mul_of_pos_left (profiles (t-c*h)).2.2.2 rp
    have less : 1-r-u t+r*v (t-c*h) < 1 := by linarith
    linarith only [step,ut,mul_lt_mul_of_pos_left less pos,
      mul_le_mul_of_nonneg_right big pos.le]
  refine ⟨⟨cp,upper⟩,?_⟩
  intro s
  apply lt_of_not_ge
  intro bad
  obtain ⟨t,order,diff,curv⟩ := cross ⟨s,bad⟩
  have delayed := (mono (sub_le_self t (mul_nonneg cp.le hh))).trans order
  have rel := mul_le_mul_of_nonneg_left delayed rp.le
  have loss : 1-r-u t+r*v (t-c*h) < 0 := by
    have prod := mul_pos (sub_pos.mpr hr) (sub_pos.mpr (profiles t).2.1)
    linarith only [prod,rel]
  have neg := mul_neg_of_pos_of_neg (profiles t).1 loss
  have eq := first t
  rw [diff] at eq
  linarith only [eq,second t,curv,gain t,neg]
