import OMAStatements.S_oeis_a177259_c2
import Mathlib.Init

open OMA.S_oeis_a177259_c2

private theorem separated (f : Nat → Nat) (i j : Nat)
    (hi : cycleAt f i) (hj : cycleAt f j) (hlt : i < j) : i+3 ≤ j := by
  have h₁ : j ≠ i+1 := by
    intro h
    subst j
    have e := hj.2.1
    rw [show i+1+1 = i+2 by rfl] at e
    have := hi.2.2
    omega
  have h₂ : j ≠ i+2 := by
    intro h
    subst j
    have := hj.1
    have := hi.2.2
    omega
  omega

set_option maxHeartbeats 1300000 in
private theorem computed : (List.range 7).map a = [1,0,1,1,9,41,258] := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a177259_c2.main := by
  refine ⟨?_, computed, ?_⟩
  · intro f i j hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact Or.inr (Or.inl (separated f i j hi hj h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (separated f j i hj hi h))
  · have h := computed
    change [a 0,a 1,a 2,a 3,a 4,a 5,a 6] = [1,0,1,1,9,41,258] at h
    simp only [List.cons.injEq] at h
    omega
