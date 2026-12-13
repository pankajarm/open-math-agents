import OMAStatements.S_mo_310338
import Mathlib
-- Credit: @pankajarm

namespace OMA.X217w1_310338

open OMA.S_mo_310338

theorem memD {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (u, v) ∈ directedEdges G ↔ G.Adj u v := by
  simp [directedEdges]

theorem outDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (Finset.univ.filter (fun w : V => (v, w) ∈ directedEdges G)) = G.neighborFinset v := by
  ext w
  simp [memD]

theorem inDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : (Finset.univ.filter (fun u : V => (u, v) ∈ directedEdges G)) = G.neighborFinset v := by
  ext w
  simp [memD, G.adj_comm]

theorem cardD {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (directedEdges G).card = ∑ v : V, G.degree v := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← G.card_neighborFinset_eq_degree, ← outDeg G v]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨h1, h2⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← h2]
    exact h1
  · intro p hp q hq h
    simp only [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨(v, w), by simp [hw], rfl⟩

end OMA.X217w1_310338

theorem OMA.solution : type_of% @OMA.S_mo_310338.main := by
  intro V _ _ G _
  refine ⟨fun u v => ?_, fun v => ?_, fun v => ?_, ?_, ?_⟩
  · rw [OMA.X217w1_310338.memD, OMA.X217w1_310338.memD, G.adj_comm]
  · rw [OMA.X217w1_310338.memD]
    exact G.irrefl
  · rw [OMA.X217w1_310338.outDeg, OMA.X217w1_310338.inDeg, G.card_neighborFinset_eq_degree]
    exact ⟨rfl, rfl⟩
  · exact OMA.X217w1_310338.cardD G
  · rw [OMA.X217w1_310338.cardD, G.sum_degrees_eq_twice_card_edges]
