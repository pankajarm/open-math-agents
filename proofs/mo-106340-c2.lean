import OMAStatements.S_mo_106340_c2
import Mathlib

open Matrix OMA.S_mo_106340_c2

namespace W3c106340

theorem fin_rat (H : ℕ) : Set.Finite {q : ℚ | max q.num.natAbs q.den ≤ H} := by
  have hfin : Set.Finite ((fun p : ℤ × ℤ => (p.1 : ℚ) / p.2) ''
      (Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H)) :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _
  refine hfin.subset ?_
  intro q hq
  simp only [Set.mem_ofPred_eq, max_le_iff] at hq
  refine ⟨(q.num, q.den), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · exact Rat.num_div_den q

end W3c106340

theorem OMA.solution : type_of% @OMA.S_mo_106340_c2.main := by
  intro n r B hB
  refine ⟨?_, ?_⟩
  · intro H
    refine (Set.Finite.pi (t := fun _ : Fin n => {q : ℚ | max q.num.natAbs q.den ≤ H})
      fun _ => W3c106340.fin_rat H).subset ?_
    intro v hv i _
    have : max (v i).num.natAbs (v i).den ≤ height v :=
      Finset.single_le_sum (f := fun j => max (v j).num.natAbs (v j).den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact le_trans this hv
  · classical
    have hw0 : B *ᵥ Pi.single 0 1 ≠ 0 := by
      intro h
      have h' : B *ᵥ Pi.single 0 1 = B *ᵥ 0 := by rw [h, mulVec_zero]
      have := congrFun (hB h') 0
      simp at this
    have hl0 : inLattice B (B *ᵥ Pi.single 0 1) := ⟨Pi.single 0 1, by
      congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]⟩
    have hex : ∃ k, ∃ w, w ≠ 0 ∧ inLattice B w ∧ height w = k :=
      ⟨_, _, hw0, hl0, rfl⟩
    obtain ⟨v, hv, hvl, hvk⟩ := Nat.find_spec hex
    refine ⟨v, hv, hvl, ?_, ?_⟩
    · rw [hvk]; exact Nat.find_min' hex ⟨_, hw0, hl0, rfl⟩
    · intro w hw hwl
      rw [hvk]; exact Nat.find_min' hex ⟨w, hw, hwl, rfl⟩
