import OMAStatements.S_mo_426396
import Mathlib

def OMA.addOne (m : ℕ) (π : Nat.Partition m) : {σ : Nat.Partition (m + 1) // 1 ∈ σ.parts} :=
  ⟨⟨1 ::ₘ π.parts, by
      intro i hi
      rcases Multiset.mem_cons.1 hi with h | h
      · omega
      · exact π.parts_pos h,
    by rw [Multiset.sum_cons, π.parts_sum]; omega⟩, Multiset.mem_cons_self _ _⟩

theorem OMA.addOne_bij (m : ℕ) : Function.Bijective (OMA.addOne m) := by
  constructor
  · intro a b h
    have h2 := congrArg (fun σ => σ.1.parts) h
    simp only [OMA.addOne, Multiset.cons_inj_right] at h2
    exact Nat.Partition.ext h2
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨σ.parts.erase 1, fun hi => σ.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩, ?_⟩
    · have := Multiset.sum_erase hσ
      rw [σ.parts_sum] at this
      omega
    · apply Subtype.ext
      apply Nat.Partition.ext
      simp [OMA.addOne, Multiset.cons_erase hσ]

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h0 := Fintype.card_of_bijective (OMA.addOne_bij m)
  have h1 := Fintype.card_subtype_compl (fun σ : Nat.Partition (m + 1) => 1 ∈ σ.parts)
  have h2 := Fintype.card_subtype_le (fun σ : Nat.Partition (m + 1) => 1 ∈ σ.parts)

  have e : Fintype.card {π : Nat.Partition (m + 1) // 1 ∉ π.parts} =
      Fintype.card {π : Nat.Partition (m + 1) // ¬ 1 ∈ π.parts} := rfl
  omega
