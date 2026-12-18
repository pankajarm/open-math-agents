import OMAStatements.S_mo_251890

open Set
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_251890

open OMA.S_mo_251890

noncomputable def zeroField : SmoothField ℝ ℝ where
  field := fun _ => (0 : TangentSpace 𝓘(ℝ, ℝ) _)
  smooth := by
    rw [contMDiff_iff]
    refine ⟨?_, fun x y => ?_⟩
    · rw [continuous_iff_continuousAt]
      intro x
      rw [FiberBundle.continuousAt_totalSpace]
      exact ⟨continuous_id.continuousAt, by simp; exact continuous_const.continuousAt⟩
    · exact (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contDiffOn.congr
        fun z _ => by simp [extChartAt]; rfl

lemma wordDerivative_zero (X : ℕ → SmoothField ℝ ℝ) (w : List ℕ) (x : ℝ) :
    wordDerivative ℝ ℝ X (fun _ => 0) w x = 0 := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [wordDerivative]
    have hfun : wordDerivative ℝ ℝ X (fun _ => 0) w = fun _ => 0 := funext ih
    rw [hfun, mfderiv_const]
    rfl

noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

end OMA.P_mo_251890

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251890.main) := by
  intro hmain
  have hle : OMA.S_mo_251890.plotTopology ℝ ℝ ≤ OMA.S_mo_251890.strongTopology ℝ ℝ :=
    hmain ℝ ℝ
  let g : OMA.S_mo_251890.TestFunction ℝ ℝ :=
    ⟨0, contMDiff_const, HasCompactSupport.zero⟩
  let ε : ℝ → ℝ := fun x => if x = 0 then 1 else |x|
  have hε : ∀ x : ℝ, 0 < ε x := by
    intro x
    dsimp only [ε]
    split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr h
  let X : ℕ → OMA.S_mo_251890.SmoothField ℝ ℝ := fun _ => OMA.P_mo_251890.zeroField
  have hlf : LocallyFinite (fun i : ℕ => {x : ℝ | (X i).field x ≠ 0}) := by
    intro x
    refine ⟨univ, Filter.univ_mem, ?_⟩
    have hempty : {i : ℕ | ({y : ℝ | (X i).field y ≠ 0} ∩ univ).Nonempty} = ∅ := by
      ext i
      simp [X, OMA.P_mo_251890.zeroField]
    rw [hempty]
    exact finite_empty
  let U : Set (OMA.S_mo_251890.TestFunction ℝ ℝ) :=
    {f | ∀ (x : ℝ) (w : List ℕ), w.Nodup →
      |OMA.S_mo_251890.wordDerivative ℝ ℝ X (fun y => f.val y - g.val y) w x| < ε x}
  have hU_sub : U ∈ OMA.S_mo_251890.strongSubbasis ℝ ℝ :=
    ⟨g, ε, X, hε, hlf, rfl⟩
  have hU_strong : IsOpen[OMA.S_mo_251890.strongTopology ℝ ℝ] U :=
    TopologicalSpace.isOpen_generateFrom_of_mem hU_sub
  have hU_plot : IsOpen[OMA.S_mo_251890.plotTopology ℝ ℝ] U := hle U hU_strong
  let φ : ℝ → ℝ := OMA.P_mo_251890.bump
  have hφ_smooth : ContDiff ℝ ∞ φ := OMA.P_mo_251890.bump.contDiff
  have hφ_supp : HasCompactSupport φ := OMA.P_mo_251890.bump.hasCompactSupport
  let p : OMA.S_mo_251890.UnitInterval → OMA.S_mo_251890.TestFunction ℝ ℝ :=
    fun t => ⟨fun x => t.val * φ x,
      (contDiff_const.mul hφ_smooth).contMDiff,
      hφ_supp.mul_left⟩
  have hp_plot : OMA.S_mo_251890.IsPlot ℝ ℝ p := by
    refine ⟨⟨fun tx => tx.1 * φ tx.2, ?_, fun _ _ => rfl⟩,
      tsupport φ, hφ_supp, ?_⟩
    · exact (contMDiff_fst.mul (hφ_smooth.contMDiff.comp contMDiff_snd)).contMDiffOn
    · intro t x hx
      have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [p, hφx]
  have hpre_open : IsOpen (p ⁻¹' U) := by
    have hle_p : TopologicalSpace.coinduced p inferInstance ≤ OMA.S_mo_251890.plotTopology ℝ ℝ :=
      le_iSup (fun q : {q : OMA.S_mo_251890.UnitInterval → OMA.S_mo_251890.TestFunction ℝ ℝ //
        OMA.S_mo_251890.IsPlot ℝ ℝ q} => TopologicalSpace.coinduced q.val inferInstance) ⟨p, hp_plot⟩
    exact hle_p U hU_plot
  have h0_mem : (⟨0, by norm_num⟩ : OMA.S_mo_251890.UnitInterval) ∈ p ⁻¹' U := by
    intro x w _
    have hzero : (fun y => (p ⟨0, by norm_num⟩).val y - g.val y) = fun _ => 0 := by
      ext y; simp [p, g]
    rw [hzero, OMA.P_mo_251890.wordDerivative_zero, abs_zero]
    exact hε x
  rw [Metric.isOpen_iff] at hpre_open
  rcases hpre_open ⟨0, by norm_num⟩ h0_mem with ⟨δ, hδ, hball⟩
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_le : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let t' : OMA.S_mo_251890.UnitInterval := ⟨t, ht_pos.le, ht_le⟩
  have ht'_mem : t' ∈ p ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    simpa [t', abs_of_pos ht_pos] using ht_lt
  have hbound := ht'_mem (t / 2) [] List.nodup_nil
  simp only [OMA.S_mo_251890.wordDerivative, p, g, Pi.zero_apply, sub_zero] at hbound
  have hx_ball : t / 2 ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hφ_one : φ (t / 2) = 1 := OMA.P_mo_251890.bump.one_of_mem_closedBall hx_ball
  rw [hφ_one, mul_one, abs_of_pos ht_pos] at hbound
  have hε_eq : ε (t / 2) = t / 2 := by
    dsimp only [ε]
    rw [if_neg (by linarith), abs_of_pos (by linarith)]
  rw [hε_eq] at hbound
  linarith
