import OMAStatements.S_oeis_a316984_c2
import Mathlib

namespace K3EProofA316984
open OMA.S_oeis_a316984_c2

lemma A_succ_succ (n : ℕ) : A (n + 2) =
    (∑ i : Fin (n + 2), if A i = A (n + 1) then 1 else 0) +
      (∑ i : Fin (n + 2), if A i = A n then 1 else 0) := by
  rw [A]

lemma freq_eq (m v : ℕ) : (∑ i : Fin m, if A i = v then 1 else 0) =
    ((Finset.range m).filter (fun i => A i = v)).card := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if A i = v then 1 else 0) m, Finset.sum_boole]
  simp

lemma freq_pos (m k : ℕ) (hk : k < m) : 1 ≤ (∑ i : Fin m, if A i = A k then 1 else 0) := by
  rw [freq_eq]
  apply Finset.card_pos.mpr
  exact ⟨k, by simp [hk]⟩

lemma two_le (n : ℕ) (hn : 2 ≤ n) : 2 ≤ A n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [A_succ_succ]
  have h1 := freq_pos (m + 2) (m + 1) (by omega)
  have h2 := freq_pos (m + 2) m (by omega)
  omega

lemma A_zero : A 0 = 0 := by rw [A]
lemma A_one : A 1 = 1 := by rw [A]

lemma lower (j : ℕ) : ((Finset.range (j + 1)).filter (fun i => A i = A j)).card ≤ A (j + 1) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    rw [A_one]
    calc ((Finset.range (0 + 1)).filter (fun i => A i = A 0)).card ≤ (Finset.range (0 + 1)).card :=
          Finset.card_filter_le _ _
      _ = 1 := by simp
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rw [show m + 1 + 1 = m + 2 by ring, A_succ_succ, freq_eq]
    omega

lemma unbounded (M : ℕ) : ∃ n : ℕ, M < A n := by
  by_contra hcon
  push Not at hcon
  -- pigeonhole on the first (M+1)*M + 1 terms
  set N := (M + 1) * M + 1
  have hmaps : ∀ i ∈ Finset.range N, A i ∈ Finset.range (M + 1) := by
    intro i _
    simp only [Finset.mem_range]
    have := hcon i
    omega
  have hlt : (Finset.range (M + 1)).card * M < (Finset.range N).card := by
    simp [N]
  obtain ⟨v, _, hv⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  set F := (Finset.range N).filter (fun i => A i = v) with hF
  have hne : F.Nonempty := by
    apply Finset.card_pos.mp
    omega
  set j := F.max' hne
  have hjF : j ∈ F := Finset.max'_mem F hne
  have hjv : A j = v := (Finset.mem_filter.mp hjF).2
  have hsub : F ⊆ (Finset.range (j + 1)).filter (fun i => A i = A j) := by
    intro i hi
    have hij : i ≤ j := Finset.le_max' F i hi
    have hiv : A i = v := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [hiv, hjv]⟩
  have h1 := Finset.card_le_card hsub
  have h2 := lower j
  have h3 := hcon (j + 1)
  omega

end K3EProofA316984

open K3EProofA316984 OMA.S_oeis_a316984_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a316984_c2.main := by
  refine ⟨two_le, ?_, ?_, unbounded⟩
  · ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hj
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · interval_cases j
        · exact hj rfl
        · rw [A_one] at h; omega
      · have := two_le j h2; omega
    · rintro rfl; exact A_zero
  · ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hj
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · interval_cases j
        · rw [A_zero] at h; omega
        · exact hj rfl
      · have := two_le j h2; omega
    · rintro rfl; exact A_one
