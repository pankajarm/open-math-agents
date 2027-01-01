import OMAStatements.S_oeis_a387331_c2
import Mathlib.Init

open OMA.S_oeis_a387331_c2

private theorem first : least 1 2 ∧ least 2 1 ∧ least 3 4 := by
  unfold least qualifies
  decide +kernel

private theorem middle : least 4 1 ∧ least 5 2 ∧ least 6 2 := by
  unfold least qualifies
  decide +kernel

private theorem seventh : least 7 4 := by
  unfold least qualifies
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a387331_c2.main := by
  constructor
  · exact ⟨first.1, first.2.1, first.2.2, middle.1, middle.2.1, middle.2.2, seventh⟩
  · rintro d n k hd ⟨r,hr⟩ ⟨hk,hq,_⟩
    have he : d*(r*k) = n*k := by rw [hr,Nat.mul_assoc]
    have hp : 2 < n*k+1 := hq.1
    have hpos : 0 < r*k := by
      by_cases h0 : r*k = 0
      · rw [h0,Nat.mul_zero] at he
        omega
      · omega
    refine ⟨r*k,hpos,he,?_⟩
    rw [he]
    exact hq
