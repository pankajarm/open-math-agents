import OMAStatements.S_mo_468532

noncomputable section

namespace OMA_mo_468532_Proof

open OMA.S_mo_468532 Set Matrix ComplexConjugate

private lemma project_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : V →L[ℂ] ℂ) (w v : V) :
    project p w v = v - ((p w)⁻¹ * p v) • w := by
  simp [project, smul_eq_mul]

private lemma map_project_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : V →L[ℂ] ℂ) (w v : V) (hw : p w ≠ 0) :
    p (project p w v) = 0 := by
  rw [project_apply, map_sub, map_smul, smul_eq_mul]
  field_simp [hw]
  ring

private lemma project_self_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : V →L[ℂ] ℂ) (w : V) (hw : p w ≠ 0) :
    project p w w = 0 := by
  rw [project_apply, inv_mul_cancel₀ hw, one_smul, sub_self]

private lemma project_of_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : V →L[ℂ] ℂ) (w v : V) (hv : p v = 0) :
    project p w v = v := by
  rw [project_apply, hv, mul_zero, zero_smul, sub_zero]

private lemma project_comp_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p q : V →L[ℂ] ℂ) (w v : V) (hpw : p w ≠ 0) (hv : p v = 0) :
    project p w (project q w v) = v := by
  rw [project_apply q w v, map_sub, map_smul, project_of_ker p w v hv,
    project_self_vec p w hpw, smul_zero, sub_zero]

private lemma continuous_clm_eval {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] {p : X → V →L[ℂ] ℂ} (hp : Continuous p) :
    Continuous (fun z : X × V => p z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, v₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h1 : ∀ᶠ z : X × V in nhds (x₀, v₀),
      dist (p z.1) (p x₀) < ε / (2 * (‖v₀‖ + 1)) := by
    have hpos : 0 < ε / (2 * (‖v₀‖ + 1)) := by positivity
    exact ((hp.comp continuous_fst).continuousAt (x := (x₀, v₀))).eventually
      (Metric.ball_mem_nhds (p x₀) hpos)
  have h2 : ∀ᶠ z : X × V in nhds (x₀, v₀),
      dist z.2 v₀ < min 1 (ε / (2 * (‖p x₀‖ + 1))) := by
    have hpos : 0 < min 1 (ε / (2 * (‖p x₀‖ + 1))) := by positivity
    exact (continuous_snd.continuousAt (x := (x₀, v₀))).eventually (Metric.ball_mem_nhds v₀ hpos)
  filter_upwards [h1, h2] with ⟨x, v⟩ hx hv
  rw [dist_eq_norm] at hx hv ⊢
  have hv1 : ‖v - v₀‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : ‖v - v₀‖ < ε / (2 * (‖p x₀‖ + 1)) := lt_of_lt_of_le hv (min_le_right _ _)
  have hv_le : ‖v‖ ≤ ‖v₀‖ + 1 := by
    calc ‖v‖ = ‖(v - v₀) + v₀‖ := by abel_nf
      _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖v₀‖ := by linarith
      _ = ‖v₀‖ + 1 := by ring
  have hsplit : p x v - p x₀ v₀ = (p x - p x₀) v + p x₀ (v - v₀) := by
    simp [map_sub]
  rw [hsplit]
  have ha : ‖(p x - p x₀) v‖ < ε / 2 := by
    calc ‖(p x - p x₀) v‖ ≤ ‖p x - p x₀‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖p x - p x₀‖ * (‖v₀‖ + 1) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
      _ < (ε / (2 * (‖v₀‖ + 1))) * (‖v₀‖ + 1) := by
          exact mul_lt_mul_of_pos_right hx (by positivity)
      _ = ε / 2 := by field_simp
  have hb : ‖p x₀ (v - v₀)‖ < ε / 2 := by
    calc ‖p x₀ (v - v₀)‖ ≤ ‖p x₀‖ * ‖v - v₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖p x₀‖ + 1) * ‖v - v₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (‖p x₀‖ + 1) * (ε / (2 * (‖p x₀‖ + 1))) := by
          exact mul_lt_mul_of_pos_left hv2 (by positivity)
      _ = ε / 2 := by field_simp
  calc ‖(p x - p x₀) v + p x₀ (v - v₀)‖
      ≤ ‖(p x - p x₀) v‖ + ‖p x₀ (v - v₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add ha hb
    _ = ε := add_halves ε

end OMA_mo_468532_Proof

theorem OMA.solution : type_of% @OMA.S_mo_468532.main := by
  open OMA.S_mo_468532 Set Matrix ComplexConjugate OMA_mo_468532_Proof in
  refine ⟨?_, ?_, fun n => ⟨?_, ?_, ?_⟩⟩
  · -- Part 1: Section avoids critical points
    intro E _ _ π u s t x P U hx hs hmaps heq hu hπ
    have hcomp : HasFDerivWithinAt (π ∘ u) (P.comp U) s x := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      have htend : Filter.Tendsto u (nhdsWithin x s) (nhdsWithin (u x) t) :=
        hu.continuousWithinAt.tendsto_nhdsWithin hmaps
      have h1 : (fun y => π (u y) - π (u x) - P (u y - u x)) =o[nhdsWithin x s]
          (fun y => y - x) :=
        (hπ.isLittleO.comp_tendsto htend).trans_isBigO hu.isBigO_sub
      have h2 : (fun y => P (u y - u x - U (y - x))) =o[nhdsWithin x s]
          (fun y => y - x) :=
        (P.isBigO_comp _ _).trans_isLittleO hu.isLittleO
      have hsum := h1.add h2
      refine hsum.congr' (Filter.Eventually.of_forall fun y => ?_) Filter.EventuallyEq.rfl
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hid : HasFDerivWithinAt (π ∘ u) (ContinuousLinearMap.id ℝ ℂ) s x := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      refine (hasFDerivWithinAt_id (𝕜 := ℝ) x s).isLittleO.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : π (u y) = y := heq hy
      have hx' : π (u x) = x := heq hx
      simp [hy', hx']
    have hPU : P.comp U = ContinuousLinearMap.id ℝ ℂ :=
      hs.eq hcomp hid
    refine ⟨hPU, fun y => ⟨U y, ?_⟩⟩
    have := congrArg (fun f : ℂ →L[ℝ] ℂ => f y) hPU
    exact this
  · -- Part 2: Local trivialization of ker(p x)
    intro V _ _ X _ p a hp hsurj
    rcases hsurj 1 with ⟨w, hw⟩
    let U : Set X := {x : X | p x w ≠ 0}
    have heval : Continuous (fun z : X × V => p z.1 z.2) := continuous_clm_eval hp
    have hpw_cont : Continuous (fun x : X => p x w) :=
      heval.comp (continuous_id.prodMk continuous_const)
    have hU_open : IsOpen U := isOpen_ne.preimage hpw_cont
    have haU : a ∈ U := by
      show p a w ≠ 0
      rw [hw]
      exact one_ne_zero
    have hcontOn : ContinuousOn (fun z : X × V => project (p z.1) w z.2) (U ×ˢ univ) := by
      have h_eq : (fun z : X × V => project (p z.1) w z.2) =
          fun z => z.2 - ((p z.1 w)⁻¹ * p z.1 z.2) • w := by
        ext z
        exact project_apply (p z.1) w z.2
      rw [h_eq]
      have h1 : ContinuousOn (fun z : X × V => p z.1 w) (U ×ˢ univ) :=
        (hpw_cont.comp continuous_fst).continuousOn
      have h2 : ContinuousOn (fun z : X × V => (p z.1 w)⁻¹) (U ×ˢ univ) :=
        h1.inv₀ (fun z hz => hz.1)
      have h3 : ContinuousOn (fun z : X × V => p z.1 z.2) (U ×ˢ univ) :=
        heval.continuousOn
      exact continuous_snd.continuousOn.sub ((h2.mul h3).smul continuousOn_const)
    have hcontA : Continuous (fun z : X × V => project (p a) w z.2) :=
      (project (p a) w).continuous.comp continuous_snd
    refine ⟨U, w, hU_open, haU, hcontOn, hcontA, fun x hx => ?_⟩
    refine ⟨fun c => ⟨(c * (p x w)⁻¹) • w, ?_⟩,
      fun v hv => ⟨map_project_self (p x) w v hx, project_comp_ker (p a) (p x) w v haU hv⟩,
      fun v hv => ⟨map_project_self (p a) w v haU, project_comp_ker (p x) (p a) w v hx hv⟩⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  · -- Part 3: Continuity, nonvanishing, unit modulus of relative and doubled
    intro X _ A b hA hb hAdet hb0
    have hrel_cont : Continuous (fun x => relative (A x) (b x)) :=
      hA.matrix_det.div hb hb0
    have hrel_ne : ∀ x, relative (A x) (b x) ≠ 0 :=
      fun x => div_ne_zero (hAdet x) (hb0 x)
    have hdbl_cont : Continuous (fun x => doubled (relative (A x) (b x))) :=
      hrel_cont.div (Complex.continuous_conj.comp hrel_cont)
        (fun x => by simp [hrel_ne x])
    refine ⟨hrel_cont, hdbl_cont, fun x => ⟨hrel_ne x, ?_⟩⟩
    dsimp only [doubled]
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hrel_ne x))]
  · -- Part 4: Cocycle / multiplicativity
    intro A B b c
    constructor
    · simp only [relative, Matrix.det_mul, mul_div_mul_comm]
    · simp only [doubled, relative, Matrix.det_mul, map_div₀, map_mul, mul_div_mul_comm]
  · -- Part 5: Block-triangular adaptation & real Lagrangian trivialization
    intro B C hB
    have hrel_block : ∀ D : Matrix (Fin n) (Fin n) ℂ,
        relative (fromBlocks B 0 C D) B.det = D.det := fun D => by
      simp only [relative, Matrix.det_fromBlocks_zero₁₂, mul_div_cancel_left₀ _ hB]
    refine ⟨hrel_block, fun R hR => ?_⟩
    rw [hrel_block, ← RingHom.map_det Complex.ofRealHom R]
    dsimp only [doubled]
    have hR' : (R.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    change (R.det : ℂ) / conj (R.det : ℂ) = 1
    rw [Complex.conj_ofReal, div_self hR']
