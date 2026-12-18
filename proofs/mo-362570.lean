import OMAStatements.S_mo_362570

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMA.P_mo_362570

open OMA.S_mo_362570

private lemma measure_eq_zero_of_brownian {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredBrownian P F W) (x : ℝ) :
    P {ω | (W 0 - W 1) ω = x} = 0 := by
  have hlaw : P.map (W 0 - W 1) = gaussianReal 0 1 := by
    simpa using (hW.1.hasLaw_sub (0 : ℝ≥0) 1).map_eq
  have hmeas : Measurable (W 0 - W 1) :=
    ((hW.2.1 0).mono (F.le 0) le_rfl).sub ((hW.2.1 1).mono (F.le 1) le_rfl)
  have h1 : P ((W 0 - W 1) ⁻¹' {x}) = (P.map (W 0 - W 1)) {x} :=
    (Measure.map_apply hmeas (measurableSet_singleton x)).symm
  rw [show {ω | (W 0 - W 1) ω = x} = (W 0 - W 1) ⁻¹' {x} from rfl, h1, hlaw,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    withDensity_apply _ (measurableSet_singleton x)]
  simp

end OMA.P_mo_362570

theorem OMA.solution : type_of% @OMA.S_mo_362570.main := by
  intro Ω m P _ F W hcomp _ hW hforall
  let b : ℝ → ℝ := fun _ => 0
  let σ : ℝ → ℝ := fun _ => 0
  let X : ℝ → ℝ≥0 → Ω → ℝ := fun x _ ω => if (W 0 - W 1) ω = x then x + 1 else x
  have hsol : OMA.S_mo_362570.Solves P F W b σ X := by
    intro x
    have hnull : P {ω | (W 0 - W 1) ω = x} = 0 :=
      OMA.P_mo_362570.measure_eq_zero_of_brownian P F W hW x
    have hmeas0 : MeasurableSet[F 0] {ω | (W 0 - W 1) ω = x} := hcomp _ hnull
    refine ⟨?_, ?_, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro t
      have hmeast : MeasurableSet[F t] {ω | (W 0 - W 1) ω = x} := F.mono bot_le _ hmeas0
      exact measurable_const.piecewise hmeast measurable_const
    · exact Filter.Eventually.of_forall fun ω => continuous_const
    · intro t
      exact measurable_const
    · exact Filter.Eventually.of_forall fun _ => continuous_const
    · intro t
      have hzero : ∀ n, OMA.S_mo_362570.itoSum W (fun s ω => σ (X x s ω)) t n = fun _ => 0 := by
        intro n
        ext ω
        simp [OMA.S_mo_362570.itoSum, σ]
      simp_rw [hzero]
      intro ε hε
      simp [edist_self, hε.ne']
    · have hae : ∀ᵐ ω ∂P, (W 0 - W 1) ω ≠ x := by
        rw [ae_iff]
        simpa using hnull
      filter_upwards [hae] with ω hω t
      simp [X, b]
      exact hω
  have hres := hforall b σ X (differentiable_const 0) (differentiable_const 0)
    ⟨0, LipschitzWith.const 0⟩ ⟨0, LipschitzWith.const 0⟩ hsol
  rcases hres with ⟨N, hN, hdiff⟩
  have hne : (Nᶜ : Set Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, measure_univ] at hN
    exact one_ne_zero hN
  rcases hne with ⟨ω, hω⟩
  have hcont : ContinuousAt (fun x : ℝ => X x 0 ω) ((W 0 - W 1) ω) :=
    (hdiff ω hω 0 ((W 0 - W 1) ω)).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont (1 / 2) (by norm_num) with ⟨δ, hδ, hball⟩
  let y : ℝ := (W 0 - W 1) ω + min (δ / 2) (1 / 4)
  have hy_ne : (W 0 - W 1) ω ≠ y := by
    dsimp [y]
    have : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    linarith
  have hdist : dist y ((W 0 - W 1) ω) < δ := by
    rw [Real.dist_eq]
    dsimp [y]
    rw [add_sub_cancel_left, abs_of_pos (lt_min (by linarith) (by norm_num))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hval := hball hdist
  simp only [X, hy_ne, ite_false, ite_true, Real.dist_eq] at hval
  have hle : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hpos : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  have habs : |y - ((W 0 - W 1) ω + 1)| = 1 - min (δ / 2) (1 / 4) := by
    dsimp [y]
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs] at hval
  linarith
