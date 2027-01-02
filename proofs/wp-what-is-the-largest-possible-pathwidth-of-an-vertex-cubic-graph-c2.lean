import OMAStatements.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph_c2
import Mathlib

namespace V3pw
open OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph_c2

theorem lower {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) {_inst : G.LocallyFinite}
    (hG : G.IsRegularOfDegree 3) (w : ℕ) (h : HasPathwidthAtMost G w) : 3 ≤ w := by
  obtain ⟨len, bag, hcov, hedge, hcont, hcard⟩ := h
  have hne : ∀ v : Fin n, (Finset.univ.filter (fun i => v ∈ bag i)).Nonempty := by
    intro v; obtain ⟨i, hi⟩ := hcov v; exact ⟨i, by simp [hi]⟩
  let L : Fin n → Fin (len + 1) := fun v => (Finset.univ.filter (fun i => v ∈ bag i)).max' (hne v)
  have hL : ∀ v, v ∈ bag (L v) := by
    intro v; have := Finset.max'_mem _ (hne v); simpa using this
  have hLle : ∀ v i, v ∈ bag i → i ≤ L v := by
    intro v i hi; exact Finset.le_max' _ _ (by simp [hi])
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ L ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsub : insert v (G.neighborFinset v) ⊆ bag (L v) := by
    intro u hu
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact hL u
    · rw [SimpleGraph.mem_neighborFinset] at hu
      obtain ⟨i, hui, hvi⟩ := hedge u v hu.symm
      exact hcont i (L v) (L u) u (hLle v i hvi) (hv u (Finset.mem_univ _)) hui (hL u)
  have hc : (insert v (G.neighborFinset v)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hG v]
  have := Finset.card_le_card hsub
  have := hcard (L v)
  omega

theorem oneBag {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : HasPathwidthAtMost G (n - 1) := by
  refine ⟨0, fun _ => Finset.univ, fun v => ⟨0, Finset.mem_univ _⟩,
    fun u v _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩, fun _ _ _ _ _ _ _ _ => Finset.mem_univ _, ?_⟩
  intro i; simp; omega

end V3pw

open Classical in
theorem OMA.solution : type_of% @OMA.S_wp_what_is_the_largest_possible_pathwidth_of_an_vertex_cubic_graph_c2.main := by
  refine ⟨fun n hn G hG w h => V3pw.lower hn G hG w h, ?_, ?_⟩
  · refine ⟨⊤, ?_, ?_, ?_⟩
    · convert SimpleGraph.IsRegularOfDegree.top (V := Fin 4); simp
    · exact V3pw.oneBag (n := 4) (by norm_num) ⊤
    · intro w hw
      have hT : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
        convert SimpleGraph.IsRegularOfDegree.top (V := Fin 4); simp
      exact V3pw.lower (by norm_num) ⊤ hT w hw
  · rintro width ⟨G, hG, hmin⟩
    exact hmin.2 (V3pw.oneBag (n := 4) (by norm_num) G)
