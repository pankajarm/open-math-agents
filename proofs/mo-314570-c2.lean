import OMAStatements.S_mo_314570_c2
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_314570_c2

theorem OMA.solution : type_of% @OMA.S_mo_314570_c2.main := by
  rintro K _ ⟨f,inj,h0,hm⟩
  have sq : ∀ y : K × K × K × K × K,
      fork (fork y y) y = (0,0,0,0,0) → fork y y = (0,0,0,0,0) := by
    rintro ⟨a,b,c,d,e⟩ h
    have ha : a = 0 := by
      have t : a*a*a = 0 := congrArg Prod.fst h
      simpa [mul_eq_zero] using t
    have hb : b = 0 := by
      have t : b*b*b = 0 := congrArg (fun z => z.2.1) h
      simpa [mul_eq_zero] using t
    have hc : c = 0 := by
      have t : c*c*c = 0 := congrArg (fun z => z.2.2.1) h
      simpa [mul_eq_zero] using t
    simp [fork,ha,hb,hc]
  let x : K × K × K × K × K × K := (0,0,0,1,1,0)
  have cube : line (line x x) x = (0,0,0,0,0,0) := by simp [line,x]
  have t : line x x = (0,0,0,0,0,0) := by
    apply inj
    rw [hm,h0]
    apply sq
    rw [← hm,← hm,cube,h0]
  simp [line,x] at t
