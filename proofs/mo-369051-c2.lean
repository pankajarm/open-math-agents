import OMAStatements.S_mo_369051_c2
import Mathlib

namespace W0_369051

open OMA.S_mo_369051_c2

lemma sum_deg {n k : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k) :
    ∑ i : Fin n, deg E i = k * E.card := by
  unfold deg
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ e ∈ E, (∑ i : Fin n, if i ∈ e then 1 else 0) = k := by
    intro e he
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hE e he]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma deg_le {n k : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k) (i : Fin n) :
    deg E i ≤ (others E i).card.choose (k - 1) := by
  rw [← Finset.card_powersetCard]
  unfold deg
  apply Finset.card_le_card_of_injOn (fun e => e.erase i)
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro j hj
      have hji := Finset.ne_of_mem_erase hj
      have hje := Finset.mem_of_mem_erase hj
      simp only [others, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hji, ?_⟩
      unfold deg
      exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he.1, hje⟩⟩
    · rw [Finset.card_erase_of_mem he.2, hE e he.1]
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    have := congrArg (insert i) hab
    simp only at this
    rwa [Finset.insert_erase ha.2, Finset.insert_erase hb.2] at this

lemma others_card {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) :
    (others E i).card ≤ n - 1 := by
  have hsub : others E i ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [others, Finset.mem_filter] at hj
    exact Finset.mem_erase.mpr ⟨hj.2.1, Finset.mem_univ _⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this

end W0_369051

open W0_369051 in
theorem OMA.solution : type_of% @OMA.S_mo_369051_c2.main := by
  intro n k E hE
  refine ⟨sum_deg E hE, ?_, fun i => ⟨deg_le E hE i, ?_⟩⟩
  · rw [sum_deg E hE]; exact Dvd.intro _ rfl
  · exact Nat.choose_le_choose _ (others_card E i)
