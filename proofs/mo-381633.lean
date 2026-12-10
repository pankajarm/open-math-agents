import OMAStatements.S_mo_381633
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_381633.main := by
  intro Ω ι mΩ μ _ m hle
  have part1 : ∀ (k : ℕ) (G : SimpleGraph ι), (∀ i, (G.neighborSet i).encard ≤ k) →
      iIndep m μ → OMA.S_mo_381633.GraphDependent m μ k G := by
    intro k G hdeg h
    refine ⟨hdeg, fun i => ?_⟩
    have hd : Disjoint ({i} : Set ι) {j | j ≠ i ∧ ¬ G.Adj i j} := by
      rw [Set.disjoint_singleton_left]
      simp
    have := indep_iSup_of_disjoint hle h hd
    simpa using this
  refine ⟨part1, ?_⟩
  constructor
  · rintro ⟨G, hdeg, hind⟩
    have hnadj : ∀ i j, ¬ G.Adj i j := by
      intro i j hij
      have h0 := hdeg i
      have : G.neighborSet i = ∅ := by
        rw [← Set.encard_eq_zero]
        exact le_antisymm (by exact_mod_cast h0) bot_le
      have hj : j ∈ G.neighborSet i := hij
      rw [this] at hj
      exact hj
    classical
    rw [iIndep_iff]
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f _
      simp
    | insert a s has ih =>
      intro f hf
      rw [Finset.set_biInter_insert, Finset.prod_insert has]
      have hB : MeasurableSet[⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j] (⋂ i ∈ s, f i) := by
        refine Finset.measurableSet_biInter s (fun i hi => ?_)
        have hia : i ≠ a := fun h => has (h ▸ hi)
        have hle' : m i ≤ ⨆ j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}, m j :=
          le_iSup₂ (f := fun j (_ : j ∈ {j | j ≠ a ∧ ¬ G.Adj a j}) => m j) i ⟨hia, hnadj a i⟩
        exact hle' _ (hf i (Finset.mem_insert_of_mem hi))
      rw [(Indep_iff _ _ μ).1 (hind a) _ _ (hf a (Finset.mem_insert_self a s)) hB]
      rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
  · intro h
    refine ⟨⊥, part1 0 ⊥ (fun i => by simp) h⟩
