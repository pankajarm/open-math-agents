import OMAStatements.S_mo_72411
import Mathlib

namespace OMA.P72411

open SimpleGraph Finset

lemma card_graphs (m : ℕ) : Nat.card (SimpleGraph (Fin m)) ≤ 2 ^ m.choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  have h1 : (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; simp
  rw [← h1, ← Finset.card_powerset, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun G => G.edgeFinset)
  · intro G _
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
    exact edgeFinset_mono le_top
  · intro G _ H _ h
    simpa using h

lemma step {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U N : Finset V) (v : V)
    (hN : N ⊆ U) (hv : v ∈ U) (hadj : ∀ w ∈ N, G.Adj v w) (s t : ℕ)
    (h : (∃ S ⊆ N, G.IsNClique (s + 1) S) ∨ (∃ S ⊆ N, Gᶜ.IsNClique t S)) :
    (∃ S ⊆ U, G.IsNClique (s + 2) S) ∨ (∃ S ⊆ U, Gᶜ.IsNClique t S) := by
  rcases h with ⟨S, hS, hc⟩ | ⟨S, hS, hc⟩
  · left
    refine ⟨insert v S, ?_, hc.insert (fun b hb => hadj b (hS hb))⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hv
    · exact hN (hS hx)
  · right
    exact ⟨S, hS.trans hN, hc⟩

lemma ramsey {V : Type*} [DecidableEq V] : ∀ n s t : ℕ, s + t = n →
    ∀ (G : SimpleGraph V) (U : Finset V), (s + t).choose s ≤ U.card →
    (∃ S ⊆ U, G.IsNClique (s + 1) S) ∨ (∃ S ⊆ U, Gᶜ.IsNClique (t + 1) S) := by
  intro n
  induction n with
  | zero =>
    intro s t hst G U hU
    obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by omega
    simp only [Nat.add_zero, Nat.choose_zero_right] at hU
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < U.card by omega)
    left
    exact ⟨{v}, by simpa using hv, by simp⟩
  | succ n ih =>
    intro s t hst G U hU
    rcases s with _ | s
    · simp only [Nat.choose_zero_right] at hU
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < U.card by omega)
      left
      exact ⟨{v}, by simpa using hv, by simp⟩
    rcases t with _ | t
    · simp only [Nat.add_zero, Nat.choose_self] at hU
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < U.card by omega)
      right
      exact ⟨{v}, by simpa using hv, by simp⟩
    classical
    have hpos : 0 < U.card := by
      have := Nat.choose_pos (show s + 1 ≤ s + 1 + (t + 1) by omega)
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hpos
    set N1 := (U.erase v).filter (fun w => G.Adj v w) with hN1
    set N2 := (U.erase v).filter (fun w => ¬ G.Adj v w) with hN2
    have hcard : N1.card + N2.card = U.card - 1 := by
      rw [hN1, hN2, Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hv]
    have hpas : (s + 1 + (t + 1)).choose (s + 1) =
        (s + (t + 1)).choose s + (s + 1 + t).choose (s + 1) := by
      have := Nat.choose_succ_succ (s + t + 1) s
      rw [show s + 1 + (t + 1) = s + t + 1 + 1 by omega, this]
      rw [show s + (t + 1) = s + t + 1 by omega, show s + 1 + t = s + t + 1 by omega]
    have hN1U : N1 ⊆ U := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter x hx)
    have hN2U : N2 ⊆ U := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_filter x hx)
    by_cases h1 : (s + (t + 1)).choose s ≤ N1.card
    · have := ih s (t + 1) (by omega) G N1 h1
      have := step G U N1 v hN1U hv (fun w hw => (Finset.mem_filter.1 hw).2) s (t + 2) this
      simpa using this
    · have h2 : (s + 1 + t).choose (s + 1) ≤ N2.card := by omega
      have h2' : (t + (s + 1)).choose t ≤ N2.card := by
        rw [Nat.choose_symm_add, show t + (s + 1) = s + 1 + t by omega]; exact h2
      have := ih t (s + 1) (by omega) Gᶜ N2 h2'
      have := step Gᶜ U N2 v hN2U hv (fun w hw => by
        have hw' := Finset.mem_filter.1 hw
        rw [compl_adj]
        exact ⟨fun h => (Finset.ne_of_mem_erase hw'.1) h.symm, hw'.2⟩) t (s + 2) this
      rw [compl_compl] at this
      rcases this with h | h
      · right; simpa using h
      · left; simpa using h

lemma count_zero (i j n : ℕ) (hn : (i + j).choose i ≤ n) : OMA.S_mo_72411.count i j n = 0 := by
  unfold OMA.S_mo_72411.count
  rw [Set.ncard_eq_zero]
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, hG, -, hGc⟩
  classical
  rcases ramsey _ i j rfl G Finset.univ (by simpa using hn) with ⟨S, -, hS⟩ | ⟨S, -, hS⟩
  · exact hG S hS
  · exact hGc S hS

lemma count_le (i j n : ℕ) : OMA.S_mo_72411.count i j n ≤ 2 ^ n.choose 2 := by
  unfold OMA.S_mo_72411.count
  calc _ ≤ Nat.card (SimpleGraph (Fin n)) := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
    _ ≤ _ := card_graphs n

end OMA.P72411

theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  simp only
  refine ⟨fun n hn => OMA.P72411.count_zero i j n hn, ?_⟩
  have hR : 1 ≤ (i + j).choose i := Nat.choose_pos (by omega)
  rw [tsum_eq_sum (s := Finset.range ((i + j).choose i - 1))]
  · exact Finset.sum_le_sum fun n _ => OMA.P72411.count_le i j (n + 1)
  · intro n hn
    simp at hn
    exact OMA.P72411.count_zero i j (n + 1) (by omega)
