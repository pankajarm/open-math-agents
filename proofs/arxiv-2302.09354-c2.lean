import OMAStatements.S_arxiv_2302_09354_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2302_09354_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_09354_c2.main := by
  intro R W _ _ _ p q a b d pa pb qa qb
  dsimp only
  constructor
  · intro v
    refine ⟨⟨p v,0,?_⟩,⟨0,q v,?_⟩,?_,?_,?_,?_⟩
    · simp [cap]
    · simp [cap]
    · simp [cap,pa,smul_smul,mul_comm]
    · simp [cap,qb,smul_smul,mul_comm]
    · simp [cap,pb,qa]
    · simp [cap,pb,qa]
  · intro hd x y z w h
    have hp := congrArg p h
    have hq := congrArg q h
    simp [pa,pb,qa,qb] at hp hq
    have hx : (d^2-1)*(x-z) = 0 := by
      calc
        _ = d*(x*d+y-(z*d+w)) - (x+y*d-(z+w*d)) := by ring
        _ = 0 := by rw [hp,hq]; ring
    have hy : (d^2-1)*(y-w) = 0 := by
      calc
        _ = d*(x+y*d-(z+w*d)) - (x*d+y-(z*d+w)) := by ring
        _ = 0 := by rw [hp,hq]; ring
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr hd)),
      sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr hd))⟩
