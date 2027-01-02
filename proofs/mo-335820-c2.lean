import OMAStatements.S_mo_335820_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Group.Pi.Basic

open OMA.S_mo_335820_c2

theorem OMA.solution : type_of% @OMA.S_mo_335820_c2.main := by
  intro n a b h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v e
    funext i
    have eq := congrFun e i
    rcases h i with ha|hb
    · exact mul_left_cancel₀ ha (congrArg Prod.fst eq)
    · exact mul_left_cancel₀ hb (congrArg (fun p => p.2.1) eq)
  · intro f
    refine ⟨fun i => (0,0,-f i),?_⟩
    funext i; simp [curlH]
  · intro f
    funext i
    simp [curlH,gradH,mul_left_comm]
  · intro x hx
    constructor
    · intro hz
      have coord : ∀ i, ∃ u, (a i * u,b i * u,(0 : ℂ)) = x i := by
        intro i
        have t : (x i).2.2 = 0 := congrFun hz i
        have eq : a i * (x i).2.1 = b i * (x i).1 := by
          have y := congrFun hx i
          simpa [curlH,t,sub_eq_zero] using y
        rcases h i with ha|hb
        · refine ⟨(x i).1 / a i,?_⟩
          apply Prod.ext
          · exact mul_div_cancel₀ _ ha
          · apply Prod.ext
            · change b i * ((x i).1 / a i) = (x i).2.1
              rw [← mul_div_assoc, ← eq, mul_div_cancel_left₀ _ ha]
            · exact t.symm
        · refine ⟨(x i).2.1 / b i,?_⟩
          apply Prod.ext
          · change a i * ((x i).2.1 / b i) = (x i).1
            rw [← mul_div_assoc, eq, mul_div_cancel_left₀ _ hb]
          · exact Prod.ext (mul_div_cancel₀ _ hb) t.symm
      choose f hf using coord
      exact ⟨f,funext hf⟩
    · rintro ⟨u,rfl⟩; rfl
  · let L := fun (c : Fin n → ℂ) (i : Fin n) =>
      if a i = 0 then (-c i / b i,0,c i) else (0,c i / a i,c i)
    have e (c : Fin n → ℂ) : curlH a b (L c) = 0 ∧ periodH (L c) = c := by
      constructor
      · funext i
        by_cases ha : a i = 0
        · have hb := (h i).resolve_left (not_not.mpr ha)
          simp [curlH,L,ha,mul_div_cancel₀ _ hb]
        · simp [curlH,L,ha,mul_div_cancel₀ _ ha]
      · funext i; by_cases ha : a i = 0 <;> simp [periodH,L,ha]
    refine ⟨L,e,?_⟩
    intro W _ B P inc hp hi c d hm
    have he := hp _ hm
    rw [map_sub,hi,hi,(e c).2,(e d).2,sub_eq_zero] at he
    exact he
