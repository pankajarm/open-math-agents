import OMAStatements.S_mo_378139
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_378139.main := by
  intro A hA hAD
  have hne : ∀ n, (A n \ ⋃ i ∈ Finset.range n, A i).Nonempty := by
    intro n
    have hfin : (A n ∩ ⋃ i ∈ Finset.range n, A i).Finite := by
      rw [Set.inter_iUnion₂]
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun i hi => ?_
      have : i < n := Finset.mem_range.1 hi
      exact hAD n i (by omega)
    have := (hA n).sdiff hfin
    rw [Set.sdiff_self_inter] at this
    exact this.nonempty
  choose a ha using hne
  have key : ∀ m k, a k ∈ A m → k ≤ m := by
    intro m k hk
    by_contra h
    push Not at h
    exact (ha k).2 (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 h)) hk)
  refine ⟨(Set.range a)ᶜ, fun m => ?_, fun n h => ?_⟩
  · have hfin : (A m ∩ Set.range a).Finite := by
      refine ((Set.finite_Iic m).image a).subset ?_
      rintro x ⟨hx, k, rfl⟩
      exact ⟨k, key m k hx, rfl⟩
    exact ((hA m).sdiff hfin).mono fun x hx => ⟨hx.1, fun hr => hx.2 ⟨hx.1, hr⟩⟩
  · exact h (ha n).1 ⟨n, rfl⟩
