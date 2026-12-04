import OMAStatements.S_arxiv_2306_14547
import Mathlib

namespace OMA.W216

open MeasureTheory

theorem fzero {d : ℕ} (hd : 2 ≤ d) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (h1 : ContDiff ℝ ⊤ g) (h2 : HasCompactSupport g) : g = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  have hne : (tsupport g)ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    have : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := h ▸ h2
    exact (noncompact_univ (EuclideanSpace ℝ (Fin d))) this
  obtain ⟨z, hz⟩ := hne
  have hz' : g =ᶠ[nhds z] 0 := (notMem_tsupport_iff_eventuallyEq).1 hz
  have ha : AnalyticOnNhd ℝ g Set.univ := h1.analyticOnNhd
  funext x
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz' (Set.mem_univ x)

end OMA.W216

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14547.main := by
  intro d hd q r β hq hr hβ _ _
  refine ⟨1, one_pos, ?_⟩
  intro N f hf c
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hr2 : (r / 2 : ℝ) ≠ 0 := by positivity
    have hqr : (0 : ℝ) < q / r := by apply div_pos <;> linarith
    have hq2 : (0 : ℝ) < 2 / q := by apply div_pos <;> linarith
    simp only [OMA.S_arxiv_2306_14547.mixedNorm, Finset.univ_eq_empty, Finset.sum_empty,
      norm_zero, Real.zero_rpow hr2, ENNReal.ofReal_zero, lintegral_zero,
      ENNReal.zero_rpow_of_pos hqr, ENNReal.zero_rpow_of_pos hq2]
    exact bot_le
  · exfalso
    obtain ⟨hreg, horth⟩ := hf
    have h0 := OMA.W216.fzero hd (f ⟨0, hN⟩) (hreg ⟨0, hN⟩).1 (hreg ⟨0, hN⟩).2.1
    have := horth ⟨0, hN⟩ ⟨0, hN⟩
    rw [h0] at this
    simp at this
    exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) this.symm
