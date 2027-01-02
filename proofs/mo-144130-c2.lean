import OMAStatements.S_mo_144130_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_144130_c2

theorem OMA.solution : type_of% @OMA.S_mo_144130_c2.main := by
  intro R S k _ _ _ i r s t add lin res lift A B
  rintro ⟨P,hdet,hP⟩
  have right (x : S) (a : R) : t (x*i a) = t x * a := by
    rw [mul_comm x,lin,mul_comm]
  let T := entries t P
  have hT : product A T = product T B := by
    have eq := congrArg (entries t) hP
    simpa only [T,entries,product,add,lin,right] using eq
  have hres : r (det T) = 1 := by
    calc
      r (det T) = s (det P) := by
        simp only [T,entries,det,map_sub,map_mul,res]
      _ = 1 := by rw [hdet,map_one]
  obtain ⟨z,hz⟩ := lift _ hres
  let scale := entries (fun x : R => z*x)
  refine ⟨scale T,?_,?_⟩
  · calc
      det (scale T) = z*z*det T := by
        simp only [scale,entries,det]
        ring
      _ = 1 := hz
  · calc
      product A (scale T) = scale (product A T) := by
        simp only [scale,entries,product,mul_add]
        congr 1 <;> ring
      _ = scale (product T B) := congrArg scale hT
      _ = product (scale T) B := by
        simp only [scale,entries,product,mul_add,mul_assoc]
