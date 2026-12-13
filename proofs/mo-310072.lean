import OMAStatements.S_mo_310072
import Mathlib
-- Credit: @pankajarm

theorem x202w7_counts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hdeg : ∀ v : V, G.degree v = 3 ∨ G.degree v = 1) :
    Fintype.card V = (Finset.univ.filter (fun v : V => G.degree v = 3)).card
        + (Finset.univ.filter (fun v : V => G.degree v = 1)).card ∧
    2 * G.edgeFinset.card = 3 * (Finset.univ.filter (fun v : V => G.degree v = 3)).card
        + (Finset.univ.filter (fun v : V => G.degree v = 1)).card := by
  have hfilt : (Finset.univ.filter (fun v : V => G.degree v = 1))
      = Finset.univ.filter (fun v : V => ¬ G.degree v = 3) := by
    ext v; rcases hdeg v with h | h <;> simp [h]
  constructor
  · rw [hfilt, Finset.card_filter_add_card_filter_not]; rfl
  · rw [← G.sum_degrees_eq_twice_card_edges,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => G.degree v = 3), ← hfilt]
    rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
      Finset.sum_congr rfl (g := fun _ => 1) (fun v hv => (Finset.mem_filter.mp hv).2)]
    simp [mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_310072.main := by
  intro V _ _ G _ g b h2 hdeg h3 h1
  obtain ⟨hc, he⟩ := x202w7_counts G hdeg
  rw [h3, h1] at hc he
  refine ⟨by omega, by omega, ?_⟩
  have e1 : Fintype.card V = 2 * g + 2 * b - 2 := by omega
  have e2 : G.edgeFinset.card = 3 * g + 2 * b - 3 := by omega
  rw [e1, e2]
  push_cast [show 2 ≤ 2 * g + 2 * b by omega, show 3 ≤ 3 * g + 2 * b by omega]
  ring
