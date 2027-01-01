import OMAStatements.S_oeis_a198015_c2
import Mathlib.Init

open OMA.S_oeis_a198015_c2

private theorem expansion :
    (List.replicate 6 [1,-1] ++ List.replicate 3 [1,1] ++ [[1,0,1],[1,1,1]]).foldr
      mulPoly [1] = denominator := by
  decide +kernel

private theorem computed (i : Fin 41) :
    coeff (fun n => data.getD n 0) denominator i.val = numerator.getD i.val 0 := by
  revert i
  decide +kernel

private theorem tailZero (n : Nat) : numerator.getD (n+14) 0 = 0 := by
  have hl : numerator.length ≤ n+14 := by
    have : numerator.length = 14 := rfl
    omega
  simp [List.getD,List.getElem?_eq_none hl]

theorem OMA.solution : type_of% @OMA.S_oeis_a198015_c2.main := by
  refine ⟨expansion,computed,?_⟩
  intro f h n
  have he := h (n+14)
  rw [tailZero] at he
  simp [denominator,coeff] at he
  omega
