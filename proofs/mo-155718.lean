import OMAStatements.S_mo_155718
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155718.main := by
  intro M _ next R L v hnext hstab hLn htrue hex hmono href hpass hle
  classical
  have hP : ∀ i s, L i s = v i → ∀ t ≥ s, L i t = v i := by
    intro i s h t ht
    exact le_antisymm (hle i t) (h ▸ hmono i s t ht)
  have h1 : ∀ i, ∃ t, ∀ s ≥ t, OMA.S_mo_155718.Pulse next L i s = false := by
    intro i
    obtain ⟨t, ht⟩ := hex i
    refine ⟨t, fun s hs => ?_⟩
    unfold OMA.S_mo_155718.Pulse
    rw [if_pos]
    rw [ht s hs, ht (next s) (le_trans hs (hnext s))]
  have h2 : OMA.S_mo_155718.Nice (OMA.S_mo_155718.Pulse next L) (fun _ => false) ↔
      ∀ n, ∃ t, ∀ i < n, L i t = v i := by
    constructor
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun i hi => ?_⟩
      have hc : ∀ s ≥ t, L i (next s) = L i s := by
        intro s hs
        have := ht s hs i hi
        unfold OMA.S_mo_155718.Pulse at this
        split at this
        · assumption
        · cases this
      obtain ⟨u, hu⟩ := hex i
      have a := hstab i t hc (max t u) (le_max_left _ _)
      rw [hu _ (le_max_right _ _)] at a
      exact a.symm
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun s hs i hi => ?_⟩
      unfold OMA.S_mo_155718.Pulse
      rw [if_pos]
      rw [hP i t (ht i hi) s hs, hP i t (ht i hi) (next s) (le_trans hs (hnext s))]
  have h3 : (∀ n : M, ∃ t, ∀ i < n, L i t = v i) ↔
      ∀ n, ∃ t, ∀ i < n, v i ≤ t ∧ ∀ w < v i, ∃ u ≤ t, ¬ R i w u := by
    constructor
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨next t, fun i hi => ⟨?_, fun w hw => ?_⟩⟩
      · rw [← ht i hi]; exact hLn i t
      · rw [← ht i hi] at hw
        obtain ⟨u, hu, hr⟩ := href i t w hw
        exact ⟨u, le_trans hu (hnext t), hr⟩
    · intro h n
      obtain ⟨t, ht⟩ := h n
      refine ⟨t, fun i hi => le_antisymm (hle i t) ?_⟩
      by_contra hc
      have hc := not_le.1 hc
      obtain ⟨hv, hw⟩ := ht i hi
      obtain ⟨u, hu, hr⟩ := hw _ hc
      exact hr (hpass i t u (le_trans (hle i t) hv) hu)
  refine ⟨h1, h2, h2.trans h3, ?_, ?_⟩
  · intro h n
    obtain ⟨t, ht⟩ := (h2.trans h3).1 h n
    exact ⟨t, fun i hi => ⟨v i, (ht i hi).1, htrue i⟩⟩
  · intro a b h n
    obtain ⟨c, hc⟩ := h n
    refine ⟨c, fun s hs i hi => ?_⟩
    obtain ⟨w, hw, hu⟩ := hc i hi
    exact hu s (le_trans hw hs)
