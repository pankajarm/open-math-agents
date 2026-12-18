import OMAStatements.S_mo_246798

open OMA.S_mo_246798 Filter MeasureTheory
open scoped ENNReal

private noncomputable def idDS {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : PositiveDS μ where
  op := LinearMap.id
  positive _ hf := hf
  contractive _ _ _ := le_rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246798.main) := by
  intro hmain
  let μ₁ : Measure PUnit := Measure.dirac PUnit.unit
  have hF : OrbitRep (idDS μ₁) (fun _ => (1 : ℂ)) (fun _ _ => 1) := by
    refine ⟨memLp_const 1, rfl, fun k => ?_⟩
    have hiter : ((idDS μ₁).op : Lp ℂ 1 μ₁ → Lp ℂ 1 μ₁)^[k] = id := by
      induction k with
      | zero => rfl
      | succ k ih =>
        ext f
        simp [Function.iterate_succ_apply', ih, idDS]
    rw [hiter, id_eq]
    exact ((memLp_const (1 : ℂ)).coeFn_toLp).symm
  obtain ⟨S, hSmeas, hS1, hall⟩ :=
    hmain PUnit μ₁ (idDS μ₁) 2 (by norm_num) (fun _ => 1) (memLp_const 1) (fun _ _ => 1) hF
  have hxS : PUnit.unit ∈ S := by
    by_contra hnot
    have h0 : μ₁ S = 0 := by
      simp [μ₁, Measure.dirac_apply' _ hSmeas, hnot]
    rw [h0] at hS1
    exact zero_ne_one hS1
  let μ₂ : Measure Bool := Measure.dirac true
  let G : ℕ → Bool → ℂ := fun k y => if y = true then 0 else (k : ℂ)
  have hG : OrbitRep (idDS μ₂) (fun _ => (0 : ℂ)) G := by
    refine ⟨memLp_const 0, ?_, fun k => ?_⟩
    · ext y
      simp [G]
    · have hiter : ((idDS μ₂).op : Lp ℂ 1 μ₂ → Lp ℂ 1 μ₂)^[k] = id := by
        induction k with
        | zero => rfl
        | succ k ih =>
          ext f
          simp [Function.iterate_succ_apply', ih, idDS]
      rw [hiter, id_eq]
      have h0 : G k =ᵐ[μ₂] (fun _ : Bool => (0 : ℂ)) := by
        rw [Filter.EventuallyEq, ae_dirac_iff (MeasurableSet.of_discrete)]
        simp [G]
      exact h0.trans ((memLp_const (0 : ℂ)).coeFn_toLp).symm
  obtain ⟨c, hc⟩ := hall Bool μ₂ (idDS μ₂) (fun _ => 0) (memLp_const 0) G hG PUnit.unit hxS false
  have hre : Tendsto (fun n : ℕ => ((∑ k ∈ Finset.range n, (1 : ℂ) * G k false) / (n : ℂ)).re)
      atTop (nhds c.re) :=
    (Complex.continuous_re.tendsto c).comp hc
  have hval : ∀ n : ℕ, 0 < n →
      ((∑ k ∈ Finset.range n, (1 : ℂ) * G k false) / (n : ℂ)).re = ((n : ℝ) - 1) / 2 := by
    intro n hn
    have hsum : ∑ k ∈ Finset.range n, (1 : ℂ) * G k false =
        (((n : ℝ) * ((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by
      have hnat : (2 : ℕ) * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
        have := Finset.sum_range_id_mul_two n
        linarith
      have hreal : ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have h1 : (2 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have hn1 : 1 ≤ n := hn
          have : ((2 * ∑ k ∈ Finset.range n, k : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast [hn1] at this
          exact this
        linarith
      have hGfalse : ∀ k : ℕ, (1 : ℂ) * G k false = ((k : ℝ) : ℂ) := by
        intro k
        simp [G]
      simp_rw [hGfalse, ← Complex.ofReal_sum, hreal]
    rw [hsum, show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_div, Complex.ofReal_re]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]
  rw [Metric.tendsto_atTop] at hre
  obtain ⟨N, hN⟩ := hre 1 one_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (|c.re| + 2) + 1)
  let n := max (max N M) 1
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have h1 := hN n (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [hval n hn_pos, Real.dist_eq] at h1
  have hn_gt : 2 * (|c.re| + 2) + 1 < (n : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h2 : |((n : ℝ) - 1) / 2 - c.re| ≥ ((n : ℝ) - 1) / 2 - |c.re| := by
    have := le_abs_self (((n : ℝ) - 1) / 2 - c.re)
    have := le_abs_self c.re
    linarith
  linarith
