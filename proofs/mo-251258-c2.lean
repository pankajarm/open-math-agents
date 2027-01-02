import OMAStatements.S_mo_251258_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_251258_c2

theorem OMA.solution : type_of% @OMA.S_mo_251258_c2.main := by
  intro K _ q hq
  have twice : ∀ a b c d e f : K, action q (action q (a,b,c,d,e,f)) =
      (q^2*f,b,d,c,e,a/q^2) := by
    intro a b c d e f
    simp only [action, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    simp only [wedge, companion, action, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨a,b,c,d,e,f⟩
    rw [twice, twice]
    simp [hq]
    field_simp
  · refine ⟨(1,0,0,0,0,0), ?_⟩
    rw [twice]
    simp
  · rintro ⟨a,b,c,d,e,f⟩
    constructor
    · simp only [action, Prod.mk.injEq]
      rintro ⟨ha,hb,hc,hd,_,_⟩
      refine ⟨f,e,?_,hb.symm,hc.symm,?_,rfl,rfl⟩
      · rw [← ha, ← hc]; ring
      · rw [← hd, ← ha, ← hc]; field_simp
    · rintro ⟨r,s,h⟩
      rw [h]
      simp only [action, Prod.mk.injEq]
      refine ⟨?_,trivial,trivial,?_,?_,?_⟩ <;> field_simp
  · rintro ⟨a,b,c,d,e,f⟩
    rw [twice]
    constructor
    · simp only [Prod.mk.injEq]
      rintro ⟨ha,_,hc,_,_,_⟩
      exact ⟨f,b,d,e,ha.symm,rfl,hc.symm,rfl,rfl,rfl⟩
    · rintro ⟨r,s,t,u,h⟩
      have h' := congrArg (fun w => action q (action q w)) h
      rw [twice, twice] at h'
      rw [h',h]
      simp [hq]
