import OMAStatements.S_mo_512822
import Mathlib
-- Credit: @pankajarm

open Topology Filter

namespace OMA.X199w5D

open OMA.S_mo_512822

theorem initSeg_of_subset {x y : Finset ℕ} {Z : ℕ → Bool} (hx : IsInitSegOf x Z)
    (hy : IsInitSegOf y Z) (hxy : x ⊆ y) : IsInitSeg x y := by
  refine ⟨hxy, ?_⟩
  intro a ha b hb hba
  exact hx.2 a ha b (hy.1 b hb) hba

theorem initSeg_chain {x y : Finset ℕ} {Z : ℕ → Bool} (hx : IsInitSegOf x Z)
    (hy : IsInitSegOf y Z) : x ⊆ y ∨ y ⊆ x := by
  by_cases h : ∃ a ∈ y, a ∉ x
  · obtain ⟨a, hay, hax⟩ := h
    left
    intro b hb
    rcases lt_trichotomy b a with hba | hba | hba
    · exact hy.2 a hay b (hx.1 b hb) hba
    · exact absurd (hba ▸ hb) hax
    · exact absurd (hx.2 b hb a (hy.1 a hay) hba) hax
  · push Not at h
    right
    exact h

theorem initSeg_transfer {x : Finset ℕ} {X X' : ℕ → Bool} (hx : IsInitSegOf x X)
    (hag : ∀ a ∈ Set.Iic (x.sup id), X' a = X a) : IsInitSegOf x X' := by
  have hle : ∀ a ∈ x, a ≤ x.sup id := fun a ha => Finset.le_sup (f := id) ha
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [hag a (hle a ha)]
    exact hx.1 a ha
  · intro a ha b hb hba
    have hbB : b ∈ Set.Iic (x.sup id) := le_trans hba.le (hle a ha)
    rw [hag b hbB] at hb
    exact hx.2 a ha b hb hba

theorem ev_agree (X : InfSub) (B : ℕ) :
    ∀ᶠ X' in 𝓝 X, ∀ a ∈ Set.Iic B, X'.1 a = X.1 a := by
  rw [Filter.eventually_all_finite (Set.finite_Iic B)]
  intro a _
  have hc : Continuous (fun X' : InfSub => X'.1 a) :=
    (continuous_apply a).comp continuous_subtype_val
  have := hc.continuousAt (x := X)
  rw [ContinuousAt, nhds_discrete Bool, tendsto_pure] at this
  exact this

theorem solD : type_of% @OMA.S_mo_512822.main := by
  intro α hα hinf
  apply Continuous.subtype_mk
  apply continuous_pi
  intro n
  rw [continuous_iff_continuousAt]
  intro X
  rw [ContinuousAt, nhds_discrete Bool, tendsto_pure]
  by_cases h : ∃ x : Finset ℕ, IsInitSegOf x X.1 ∧ n ∈ α x
  · obtain ⟨x, hx, hn⟩ := h
    have h0 : inducedIndicator α X.1 n = true := by
      simp only [inducedIndicator, decide_eq_true_eq]
      exact ⟨x, hx, hn⟩
    filter_upwards [ev_agree X (x.sup id)] with X' hX'
    rw [h0]
    simp only [inducedIndicator, decide_eq_true_eq]
    exact ⟨x, initSeg_transfer hx hX', hn⟩
  · push Not at h
    have h0 : inducedIndicator α X.1 n = false := by
      simp only [inducedIndicator, decide_eq_false_iff_not]
      push Not
      exact h
    obtain ⟨m, hm, hnm⟩ := (hinf X).exists_gt n
    have hm' : ∃ x : Finset ℕ, IsInitSegOf x X.1 ∧ m ∈ α x := by
      simpa [inducedIndicator] using hm
    obtain ⟨x0, hx0, hmx0⟩ := hm'
    have hnx0 : n ∉ α x0 := h x0 hx0
    filter_upwards [ev_agree X (x0.sup id)] with X' hX'
    rw [h0]
    simp only [inducedIndicator, decide_eq_false_iff_not]
    rintro ⟨y, hy, hny⟩
    have hx0' := initSeg_transfer hx0 hX'
    rcases initSeg_chain hx0' hy with hsub | hsub
    · have hseg := hα _ _ (initSeg_of_subset hx0' hy hsub)
      exact hnx0 (hseg.2 m hmx0 n hny hnm)
    · have hseg := hα _ _ (initSeg_of_subset hy hx0' hsub)
      exact hnx0 (hseg.1 hny)

end OMA.X199w5D

theorem OMA.solution : type_of% @OMA.S_mo_512822.main := OMA.X199w5D.solD
