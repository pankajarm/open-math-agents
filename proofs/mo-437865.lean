import OMAStatements.S_mo_437865
import Mathlib
-- Credit: @pankajarm

theorem OMA.x437865_down (N : ℕ) (g : Fin N → ℝ) (hg : Monotone g) (γ₀ : ℝ) (j : Fin N) :
    g j ≤ γ₀ ↔ (j : ℕ) < (Finset.univ.filter (fun j : Fin N => g j ≤ γ₀)).card := by
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun j : Fin N => g j ≤ γ₀) := by
      intro x hx
      simp only [Finset.mem_Iic] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hg hx).trans h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    push Not at hc
    have hsub : Finset.univ.filter (fun j : Fin N => g j ≤ γ₀) ⊆ Finset.Iio j := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_Iio]
      by_contra hxj
      push Not at hxj
      exact absurd ((hg hxj).trans hx) (not_le.mpr hc)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_437865.main := by
  refine ⟨fun f l r h => Finset.sum_Ico_eq_sub f h, ?_⟩
  intro N f β
  refine ⟨Tuple.sort β, Tuple.monotone_sort β, ?_⟩
  intro γ₀
  set σ := Tuple.sort β
  have hmono : Monotone (β ∘ σ) := Tuple.monotone_sort β
  refine ⟨(Finset.univ.filter (fun j : Fin N => (β ∘ σ) j ≤ γ₀)).card, ?_, ?_, ?_⟩
  · exact (Finset.card_le_univ _).trans (by simp)
  · intro j; exact OMA.x437865_down N (β ∘ σ) hmono γ₀ j
  · have hfil : Finset.univ.filter (fun j : Fin N => (j : ℕ) <
        (Finset.univ.filter (fun j : Fin N => (β ∘ σ) j ≤ γ₀)).card) =
        Finset.univ.filter (fun j : Fin N => β (σ j) ≤ γ₀) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (OMA.x437865_down N (β ∘ σ) hmono γ₀ j).symm
    rw [hfil, Finset.sum_filter, Finset.sum_filter]
    exact (Equiv.sum_comp σ (fun i => if β i ≤ γ₀ then f i else 0)).symm
