import OMAStatements.S_oeis_a339415
import Mathlib
open OMA.S_oeis_a339415 in
theorem OMA.solution : type_of% @OMA.S_oeis_a339415.main := by
  intro hG p q hpq
  obtain ⟨h2p, hp, hq, hlt, hnt, h4⟩ := hpq
  have hpodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have hq2 : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · rcases hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  have h4' : ¬ (q - p) % 4 = 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
  have hq5 : 5 ≤ q := by omega
  have hr : ((p + q) / 2) % 2 = 0 := by omega
  refine ⟨Nat.even_iff.mpr hr, by omega, ?_⟩
  set r := (p + q) / 2 with hrdef
  obtain ⟨s, t, hs, ht, hst⟩ := hG (r / 2) (by omega)
  have key : ∃ u, u ∈ (Finset.range (r / 2 + 1)).filter fun s => s.Prime ∧ (r - s).Prime := by
    rcases le_total s t with h | h
    · refine ⟨s, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, hs, ?_⟩
      have : r - s = t := by omega
      rw [this]; exact ht
    · refine ⟨t, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ht, ?_⟩
      have : r - t = s := by omega
      rw [this]; exact hs
  obtain ⟨u, hu⟩ := key
  unfold row
  intro hnil
  have hm := List.mem_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (a := (q - p) * Int.natAbs ((p : ℤ) + q - 4 * (u : ℤ)) / 4)
    (l := (((Finset.range (r / 2 + 1)).filter fun s => s.Prime ∧ (r - s).Prime).toList.map
    (fun s : ℕ => (q - p) * Int.natAbs ((p : ℤ) + q - 4 * (s : ℤ)) / 4)))
  have : (q - p) * Int.natAbs ((p : ℤ) + q - 4 * (u : ℤ)) / 4 ∈ (((Finset.range (r / 2 + 1)).filter fun s => s.Prime ∧ (r - s).Prime).toList.map
    (fun s : ℕ => (q - p) * Int.natAbs ((p : ℤ) + q - 4 * (s : ℤ)) / 4)) :=
    List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hu, rfl⟩
  rw [← hm] at this
  simp only at hnil
  rw [hnil] at this
  simp at this
