import OMAStatements.S_mo_409448
import Mathlib
-- Credit: @pankajarm

namespace OMA.X409448

open MeasureTheory

theorem expand {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] ℝ) (x : Fin d → ℝ) :
    L x = ∑ i : Fin d, x i * L (Pi.single i (1 : ℝ)) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : (Pi.single i (x i) : Fin d → ℝ) = x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext k
    by_cases h : k = i
    · subst h
      simp
    · simp [h]
  rw [this, map_smul, smul_eq_mul]

theorem part1 (d : ℕ) (ω : (Fin d → ℝ) → Fin d → ℝ)
    (Dω : (Fin d → ℝ) → Fin d → (Fin d → ℝ) →L[ℝ] ℝ)
    (hω : ∀ (y : Fin d → ℝ) (j : Fin d), HasFDerivAt (fun z => ω z j) (Dω y j) y)
    (hc : ∀ (j : Fin d), Continuous (fun y => Dω y j))
    (hs : ∀ (y : Fin d → ℝ) (i j : Fin d),
        Dω y i (Pi.single j (1 : ℝ)) = Dω y j (Pi.single i (1 : ℝ)))
    (x : Fin d → ℝ) (j : Fin d) :
    ∫ t in (0 : ℝ)..1,
        (ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) =
      ω x j := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * ω (s • x) j)
      (ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) t :=
      (hasDerivAt_id t).smul_const x
    have h2 := HasFDerivAt.comp_hasDerivAt (l := fun z => ω z j) t (hω (t • x) j) h1
    have h3 : HasDerivAt (fun s : ℝ => s * ω (s • x) j)
        (1 * ω (t • x) j + t * Dω (t • x) j ((1 : ℝ) • x)) t := (hasDerivAt_id' t).mul h2
    refine h3.congr_deriv ?_
    rw [one_smul, one_mul]
    rw [expand (Dω (t • x) j) x]
    congr 2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hs]
  have hωc : ∀ k : Fin d, Continuous (fun z => ω z k) := fun k =>
    continuous_iff_continuousAt.2 (fun y => (hω y k).continuousAt)
  have hcont : Continuous (fun t : ℝ =>
      ω (t • x) j + t * ∑ i : Fin d, x i * Dω (t • x) i (Pi.single j (1 : ℝ))) := by
    apply Continuous.add
    · exact (hωc j).comp (continuous_id.smul continuous_const)
    · apply continuous_id.mul
      apply continuous_finsetSum
      intro i _
      apply continuous_const.mul
      have hci : Continuous (fun t : ℝ => Dω (t • x) i) :=
        (hc i).comp (continuous_id.smul continuous_const)
      exact hci.clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp

end OMA.X409448

theorem OMA.solution : type_of% @OMA.S_mo_409448.main := by
  intro d ω Dω hω hc hs
  refine ⟨OMA.X409448.part1 d ω Dω hω hc hs, ?_⟩
  intro U μ f hU hf
  apply MeasureTheory.setIntegral_congr_fun hU
  intro x hx
  simp only [hf x hx]
