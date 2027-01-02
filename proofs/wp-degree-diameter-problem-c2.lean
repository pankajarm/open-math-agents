import OMAStatements.S_wp_degree_diameter_problem_c2
import Mathlib

namespace V1DegDiam

open OMA.S_wp_degree_diameter_problem_c2 SimpleGraph

theorem complete_mem (d k : ℕ) (hd : 0 < d) (hk : 0 < k) : d + 1 ∈ vertexCounts d k := by
  have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨Fin (d + 1), inferInstance, ⊤, Fintype.card_fin _, fun v => ?_, ?_⟩
  · have : (⊤ : SimpleGraph (Fin (d + 1))).neighborSet v = Set.univ \ {v} := by
      ext w; simp [eq_comm]
    rw [this, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  · rw [ediam_top]; exact_mod_cast hk

theorem upper (d c : ℕ) (hc : c ∈ vertexCounts d 1) : c ≤ d + 1 := by
  obtain ⟨V, _, G, hcard, hdeg, hdiam⟩ := hc
  subst hcard
  by_cases hV : IsEmpty V
  · rw [Fintype.card_eq_zero]; omega
  obtain ⟨v⟩ := not_isEmpty_iff.mp hV
  have hsub : Set.univ \ {v} ⊆ G.neighborSet v := by
    intro w hw
    have hne : w ≠ v := by simpa using hw
    have h1 : G.edist v w ≤ 1 := (edist_le_ediam).trans (by exact_mod_cast hdiam)
    rcases edist_le_one_iff_adj_or_eq.mp h1 with h | h
    · exact h
    · exact absurd h.symm hne
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ,
    Nat.card_eq_fintype_card] at this
  have := hdeg v
  omega

end V1DegDiam

open V1DegDiam OMA.S_wp_degree_diameter_problem_c2 in
theorem OMA.solution : type_of% @OMA.S_wp_degree_diameter_problem_c2.main := by
  intro d hd
  refine ⟨?_, fun k hk => complete_mem d k hd hk⟩
  have hmem := complete_mem d 1 hd one_pos
  have hbdd : BddAbove (vertexCounts d 1) := ⟨d + 1, fun c hc => upper d c hc⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ (fun c hc => upper d c hc)) (le_csSup hbdd hmem)
