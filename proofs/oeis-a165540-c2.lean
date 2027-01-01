import OMAStatements.S_oeis_a165540_c2
import Mathlib.Init

open OMA.S_oeis_a165540_c2

private theorem criterion (f : Nat → Nat) (n : Nat)
    (hf : ∀ i, i < n → f i ≠ f n) :
    ¬ bad f (n+1) ↔ ¬ bad f n ∧ fits f n := by
  constructor
  · intro h
    constructor
    · rintro ⟨l,k,j,i,hbad⟩
      exact h ⟨⟨l.val,by omega⟩,k,j,i,hbad⟩
    · intro k j i hij hjk
      have hi := hf i.val (by omega)
      have hk := hf k.val k.isLt
      have no : ¬ (f k.val < f n ∨ f n < f i.val) :=
        fun hb => h ⟨⟨n,by omega⟩,k,j,i,hij,hjk,hb⟩
      omega
  · rintro ⟨prev,fit⟩ ⟨⟨l,hl⟩,k,j,i,hij,hjk,hbad⟩
    by_cases h : l < n
    · exact prev ⟨⟨l,h⟩,k,j,i,hij,hjk,hbad⟩
    · have e : l = n := by omega
      subst l
      have := fit k j i hij hjk
      change f k.val < f n ∨ f n < f i.val at hbad
      omega

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a165540_c2.main := by
  refine ⟨criterion, ?_⟩
  decide +kernel
