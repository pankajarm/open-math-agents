import OMAStatements.S_arxiv_2006_13480_c2
import Mathlib

open OMA.S_arxiv_2006_13480_c2

namespace EulerMod4

/-- Two neighbours `p i`, `p j` of `p 0` on a path close a cycle of length `j - i + 2`. -/
lemma cycle_of_path {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℕ → Fin n) (m i j : ℕ)
    (hinj : ∀ a ≤ m, ∀ b ≤ m, p a = p b → a = b) (hadj : ∀ a < m, G.Adj (p a) (p (a + 1)))
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) (h1 : G.Adj (p 0) (p i)) (h2 : G.Adj (p 0) (p j)) :
    HasCycle G (j - i + 2) := by
  refine ⟨by omega, fun t => if t.val = 0 then p 0 else p (i + t.val - 1), ?_, ?_⟩
  · intro s t hst
    have hs := s.isLt
    have ht := t.isLt
    dsimp only at hst
    split_ifs at hst with h3 h4 h4
    · exact Fin.ext (by omega)
    · have := hinj _ (by omega) _ (by omega) hst; omega
    · have := hinj _ (by omega) _ (by omega) hst; omega
    · have := hinj _ (by omega) _ (by omega) hst; exact Fin.ext (by omega)
  · intro t
    have ht := t.isLt
    have hr : (finRotate (j - i + 2) t).val = if t.val = j - i + 1 then 0 else t.val + 1 := by
      rw [finRotate_succ_apply, Fin.val_add_one]
      simp only [Fin.ext_iff, Fin.val_last]
    dsimp only
    rw [hr]
    by_cases h3 : t.val = 0
    · have h4 : ¬ t.val = j - i + 1 := by omega
      rw [if_pos h3, if_neg h4, if_neg (by omega), h3]
      simpa using h1
    · by_cases h4 : t.val = j - i + 1
      · rw [if_neg h3, if_pos h4, if_pos rfl]
        have : i + t.val - 1 = j := by omega
        rw [this]
        exact h2.symm
      · rw [if_neg h3, if_neg h4, if_neg (by omega)]
        have h5 := hadj (i + t.val - 1) (by omega)
        have : i + (t.val + 1) - 1 = i + t.val - 1 + 1 := by omega
        rw [this]
        exact h5

/-- Minimum degree at least five forces a cycle of length `2` mod `4`. -/
lemma exists_cycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n)
    (hd : ∀ v, 5 ≤ G.degree v) : ∃ k, HasCycle G k ∧ k % 4 = 2 := by
  classical
  let Q : ℕ → Prop := fun m => ∃ p : ℕ → Fin n,
    (∀ a ≤ m, ∀ b ≤ m, p a = p b → a = b) ∧ ∀ a < m, G.Adj (p a) (p (a + 1))
  have hb : ∀ m, Q m → m ≤ n := by
    rintro m ⟨p, hp, -⟩
    have h1 : Function.Injective fun a : Fin (m + 1) => p a := fun a b h =>
      Fin.ext (hp _ (by omega) _ (by omega) h)
    have := Fintype.card_le_of_injective _ h1
    simp at this
    omega
  have h0 : Q 0 := ⟨fun _ => ⟨0, hn⟩, fun a ha b hb _ => by omega, fun a ha => by omega⟩
  have hQ := Nat.findGreatest_spec (P := Q) (Nat.zero_le n) h0
  set m := Nat.findGreatest Q n with hm
  have hmax : ∀ k, Q k → k ≤ m := fun k hk => Nat.le_findGreatest (hb k hk) hk
  obtain ⟨p, hp, hadj⟩ := hQ
  have hnb : ∀ w, G.Adj (p 0) w → ∃ i, 1 ≤ i ∧ i ≤ m ∧ p i = w := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i ≤ m, p i ≠ w := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact hw.ne
      · exact hcon i h hi
    have : Q (m + 1) := by
      refine ⟨fun a => if a = 0 then w else p (a - 1), fun a ha b hb hab => ?_, fun a ha => ?_⟩
      · dsimp only at hab
        split_ifs at hab with h2 h3 h3
        · omega
        · exact absurd hab.symm (h1 _ (by omega))
        · exact absurd hab (h1 _ (by omega))
        · have := hp _ (by omega) _ (by omega) hab; omega
      · dsimp only
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simpa using hw.symm
        · rw [if_neg (by omega), if_neg (by omega)]
          have h3 := hadj (a - 1) (by omega)
          have : a - 1 + 1 = a + 1 - 1 := by omega
          rw [this] at h3
          exact h3
    have := hmax _ this
    omega
  let I := (Finset.Icc 1 m).filter fun i => G.Adj (p 0) (p i)
  have hI : 5 ≤ I.card := by
    refine (hd (p 0)).trans ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card (t := I.image p) fun w hw => ?_).trans Finset.card_image_le
    have hw := (G.mem_neighborFinset _ _).1 hw
    obtain ⟨i, h1, h2, rfl⟩ := hnb w hw
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hw⟩)
  obtain ⟨i, hi, j, hj, hne, hmod⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := I) (t := Finset.range 4) (f := fun i => i % 4) (by rw [Finset.card_range]; omega)
    (fun i _ => by simpa using Nat.mod_lt i (by norm_num))
  have hi' := Finset.mem_filter.1 hi
  have hj' := Finset.mem_filter.1 hj
  have hi1 := Finset.mem_Icc.1 hi'.1
  have hj1 := Finset.mem_Icc.1 hj'.1
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, cycle_of_path G p m i j hp hadj hi1.1 h hj1.2 hi'.2 hj'.2, by omega⟩
  · exact ⟨_, cycle_of_path G p m j i hp hadj hj1.1 h hi1.2 hj'.2 hi'.2, by omega⟩

/-- In a connected 2-regular graph every cycle passes through all vertices. -/
lemma cycle_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.IsRegularOfDegree 2) {k : ℕ} (hk : HasCycle G k) : k = n := by
  classical
  obtain ⟨h3, f, hf, hadj⟩ := hk
  have hcl : ∀ i w, G.Adj (f i) w → ∃ j, f j = w := by
    intro i w hw
    by_contra hcon
    push Not at hcon
    have h1 := hadj i
    have h2 := hadj ((finRotate k).symm i)
    rw [Equiv.apply_symm_apply] at h2
    have hne : finRotate k i ≠ (finRotate k).symm i := by
      intro h
      have h4 : finRotate k (finRotate k i) = i := by rw [h, Equiv.apply_symm_apply]
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
      rw [finRotate_succ_apply, finRotate_succ_apply, add_assoc, add_eq_left] at h4
      have := congrArg Fin.val h4
      simp [Fin.val_add] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hsub : ({f (finRotate k i), f ((finRotate k).symm i), w} : Finset (Fin n)) ⊆ G.neighborFinset (f i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact h1
      · exact h2.symm
      · exact hw
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    · simpa using hcon _
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hne (hf h), hcon _⟩
  have hsurj : Function.Surjective f := by
    intro w
    obtain ⟨q⟩ := hc.preconnected (f ⟨0, by omega⟩) w
    have : ∀ {a b : Fin n}, G.Walk a b → (∃ j, f j = a) → ∃ j, f j = b := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h _ ih =>
        rintro ⟨j, rfl⟩
        exact ih (hcl j _ h)
    exact this q ⟨_, rfl⟩
  simpa using Fintype.card_of_bijective ⟨hf, hsurj⟩

end EulerMod4

open EulerMod4 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13480_c2.main := by
  have pos : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], InE013 G → 0 < n ∧ ∀ v, 0 < G.degree v := by
    intro n G _ h
    obtain ⟨k, ⟨h3, f, hf, -⟩, -⟩ := h.2.2.2.1
    have hn : k ≤ n := by simpa using Fintype.card_le_of_injective f hf
    refine ⟨by omega, fun v => ?_⟩
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact h.1.preconnected.degree_pos_of_nontrivial v
  have small : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], InE013 G →
      ∃ v, G.degree v = 2 ∨ G.degree v = 4 := by
    intro n G _ h
    by_contra hcon
    push Not at hcon
    obtain ⟨hn, hp⟩ := pos n G h
    obtain ⟨k, hk, hk2⟩ := exists_cycle G hn fun v => by
      have h1 := hcon v
      have h2 := hp v
      obtain ⟨r, hr⟩ := h.2.1 v
      omega
    have := h.2.2.1 k hk
    omega
  refine ⟨fun n G _ hn hd => exists_cycle G hn hd, small, fun n d G _ h hd => ?_, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := small n G h
    rw [hd v] at hv
    rcases hv with rfl | rfl
    · obtain ⟨k, hk, h1⟩ := h.2.2.2.1
      obtain ⟨l, hl, h2⟩ := h.2.2.2.2.1
      have e1 := cycle_length G h.1 hd hk
      have e2 := cycle_length G h.1 hd hl
      omega
    · rfl
  · have hcyc : ∀ k, 3 ≤ k → k ≤ 5 → HasCycle (⊤ : SimpleGraph (Fin 5)) k := by
      intro k h3 h5
      refine ⟨h3, Fin.castLE h5, Fin.castLE_injective h5, fun i => ?_⟩
      rw [SimpleGraph.top_adj]
      intro h
      have h4 := Fin.castLE_injective h5 h
      obtain ⟨k, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      rw [finRotate_succ_apply] at h4
      simp at h4
    refine ⟨SimpleGraph.connected_top, fun v => ?_, ?_, ⟨4, hcyc 4 (by omega) (by omega), rfl⟩,
      ⟨5, hcyc 5 (by omega) (by omega), rfl⟩, ⟨3, hcyc 3 (by omega) (by omega), rfl⟩⟩
    · rw [SimpleGraph.complete_graph_degree]
      decide
    · rintro k ⟨h3, f, hf, -⟩
      have : k ≤ 5 := by simpa using Fintype.card_le_of_injective f hf
      omega
  · intro v
    rw [SimpleGraph.complete_graph_degree]
    rfl
