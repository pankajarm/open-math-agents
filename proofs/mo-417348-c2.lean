import OMAStatements.S_mo_417348_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_417348_c2

theorem OMA.solution : type_of% @OMA.S_mo_417348_c2.main := by
  constructor
  · intro c u t
    unfold test slope
    exact ⟨by nlinarith [sq_nonneg (u+c)], by ring⟩
  intro T mass centered
  rintro ⟨F, hF⟩
  have hd : (fun x : Point => test 1 x.1) - (fun x : Point => test (-1) x.1) =
      (4 : ℝ) • (fun x : Point => x.1) := by
    funext x
    change test 1 x.1 - test (-1) x.1 = 4*x.1
    unfold test
    ring
  have hs : (fun x : Point => slope 1 x.1) - (fun x : Point => slope (-1) x.1) =
      (4 : ℝ) • (fun _ : Point => (1 : ℝ)) := by
    funext x
    change slope 1 x.1 - slope (-1) x.1 = 4*1
    unfold slope
    ring
  have h := congrArg T hd
  rw [map_sub, map_smul, centered, smul_zero, sub_eq_zero] at h
  have he := congrArg F h
  rw [hF, hF] at he
  have hh := congrArg T hs
  rw [map_sub, he, sub_self, map_smul, mass] at hh
  have bad := congrFun hh (0,0,0)
  change (0 : ℝ) = 4*1 at bad
  norm_num at bad
