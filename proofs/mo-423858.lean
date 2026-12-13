import OMAStatements.S_mo_423858
import Mathlib
-- Credit: @pankajarm

theorem OMA.aux1_423858 {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [ContinuousAdd X] [ContinuousSMul ℝ X] (E : ℕ → Submodule ℝ X)
    (hc : ∀ n : ℕ, IsClosed (E n : Set X)) (hne : ∀ n : ℕ, (E n : Set X) ≠ Set.univ)
    (hU : (⋃ n : ℕ, (E n : Set X)) = Set.univ) : ¬ BaireSpace X := by
  intro hB
  have : Nonempty X := ⟨0⟩
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed hc hU
  have := Submodule.eq_top_of_nonempty_interior' (E i) hi
  exact hne i (by rw [this]; rfl)

theorem OMA.aux2_423858 (n : ℕ) :
    OMA.S_mo_423858.analyticBand (1 / ((n : ℝ) + 1)) ⊆
        OMA.S_mo_423858.analyticBand (1 / ((n : ℝ) + 2)) ∧
      ∃ c : ℕ → ℝ,
        c ∈ OMA.S_mo_423858.analyticBand (1 / ((n : ℝ) + 2)) ∧
        c ∉ OMA.S_mo_423858.analyticBand (1 / ((n : ℝ) + 1)) := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le h1 (by linarith)
  refine ⟨?_, ?_⟩
  · intro c hc
    unfold OMA.S_mo_423858.analyticBand at hc ⊢
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hc
    gcongr
  · refine ⟨fun k => Real.exp (-(1 / ((n : ℝ) + 1) * (k : ℝ))), ?_, ?_⟩
    · show Summable _
      have hs := Real.summable_exp_nat_mul_iff.mpr
        (show 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 1) < 0 by
          have : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
            one_div_lt_one_div_of_lt h1 (by linarith)
          linarith)
      refine hs.congr (fun k => ?_)
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      congr 1
      ring
    · intro hc
      change Summable _ at hc
      have : (fun k : ℕ => |Real.exp (-(1 / ((n : ℝ) + 1) * (k : ℝ)))| *
          Real.exp (1 / ((n : ℝ) + 1) * (k : ℝ))) = fun _ => 1 := by
        funext k
        rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        simp
      rw [this] at hc
      have ht := hc.tendsto_atTop_zero
      have : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
      exact one_ne_zero (tendsto_nhds_unique this ht)

theorem OMA.solution : type_of% @OMA.S_mo_423858.main := by
  refine ⟨?_, ?_⟩
  · intro X _ _ _ _ _ E hc hne hU
    exact OMA.aux1_423858 E hc hne hU
  · intro n
    exact OMA.aux2_423858 n
