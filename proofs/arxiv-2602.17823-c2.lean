import OMAStatements.S_arxiv_2602_17823_c2
import Mathlib

open OMA.S_arxiv_2602_17823_c2

namespace WH02A

theorem path_deriv {U : Type} (b : ℝ → ℝ → U → ℝ) (h ht hx : ℝ → ℝ → ℝ) (π : ℝ → U)
    (X : ℝ → ℝ) (s : ℝ)
    (hh : ∀ s y, HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2)
      (ht s y • ContinuousLinearMap.fst ℝ ℝ ℝ + hx s y • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, y))
    (hX : HasDerivAt X (b s (X s) (π s)) s) :
    HasDerivAt (fun r => h r (X r)) (ht s (X s) + hx s (X s) * b s (X s) (π s)) s := by
  have hp : HasDerivAt (fun r => (r, X r)) ((1 : ℝ), b s (X s) (π s)) s :=
    (hasDerivAt_id s).prodMk hX
  have h2 := (hh s (X s)).comp_hasDerivAt s hp
  have e : (ht s (X s) • ContinuousLinearMap.fst ℝ ℝ ℝ + hx s (X s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((1 : ℝ), b s (X s) (π s)) = ht s (X s) + hx s (X s) * b s (X s) (π s) := by
    simp
  rw [e] at h2
  exact h2

theorem cont_path (h : ℝ → ℝ → ℝ) (ht hx : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (S : Set ℝ)
    (hh : ∀ s y, HasFDerivAt (fun p : ℝ × ℝ => h p.1 p.2)
      (ht s y • ContinuousLinearMap.fst ℝ ℝ ℝ + hx s y • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, y))
    (hX : ContinuousOn X S) : ContinuousOn (fun r => h r (X r)) S := by
  have hc : Continuous (fun p : ℝ × ℝ => h p.1 p.2) :=
    continuous_iff_continuousAt.2 fun p => (hh p.1 p.2).continuousAt
  exact hc.comp_continuousOn (continuousOn_id.prodMk hX)

end WH02A

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_17823_c2.main := by
  intro U b l g h ht hx K t T x π X htT hh hT hK hKi hX0 hXc hXd hli
  have hle : t ≤ T := htT.le
  have hder : ∀ s ∈ Set.Ioo t T, HasDerivAt (fun r => h r (X r))
      (ht s (X s) + hx s (X s) * b s (X s) (π s)) s :=
    fun s hs => WH02A.path_deriv b h ht hx π X s hh (hXd s hs)
  have hcont := WH02A.cont_path h ht hx X _ hh hXc
  have hint : IntervalIntegrable (fun s => K s - l s (X s) (π s)) MeasureTheory.volume t T :=
    hKi.sub hli
  have hsplit : (∫ s in t..T, (K s - l s (X s) (π s))) =
      (∫ s in t..T, K s) - ∫ s in t..T, l s (X s) (π s) :=
    intervalIntegral.integral_sub hKi hli
  refine ⟨?_, ?_⟩
  · have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hle hcont
      (fun s hs => (hder s hs).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).1 hint)
      (fun s hs => by
        have := hK s hs (X s) (π s)
        unfold Hcv at this
        linarith)
    rw [hsplit, hX0, hT] at key
    unfold reward dualBound
    linarith
  · intro heq
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont
      (f' := fun s => K s - l s (X s) (π s))
      (fun s hs => by
        have e := heq s hs
        unfold Hcv at e
        exact (hder s hs).congr_deriv (by linarith)) hint
    rw [hsplit, hX0, hT] at key
    unfold reward dualBound
    linarith
