import OMAStatements.S_mo_425846

namespace OMA.S_mo_425846_proof

open OMA.S_mo_425846

/-- Homeomorphism between `PUnit × (Fin 1 → ℝ)` and `ℝ`. -/
private def eR : (PUnit × (Fin 1 → ℝ)) ≃ₜ ℝ where
  toFun p := p.2 0
  invFun t := (PUnit.unit, fun _ => t)
  left_inv := fun ⟨PUnit.unit, v⟩ => by
    refine Prod.ext rfl (funext fun i => ?_)
    change v 0 = v i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_snd
  continuous_invFun := continuous_const.prodMk (continuous_pi fun _ => continuous_id)

/-- Induced homeomorphism between `OnePoint (PUnit × (Fin 1 → ℝ))` and `OnePoint ℝ`. -/
private def E1 : OnePoint (PUnit × (Fin 1 → ℝ)) ≃ₜ OnePoint ℝ :=
  eR.onePointCongr

private lemma E1_infty : E1 OnePoint.infty = OnePoint.infty := rfl
private lemma E1_symm_infty : E1.symm OnePoint.infty = OnePoint.infty := rfl

/-- Fiberwise negation as a continuous linear equivalence on `Fin 1 → ℝ`. -/
private def negCLE : (Fin 1 → ℝ) ≃L[ℝ] (Fin 1 → ℝ) where
  toFun v := -v
  invFun v := -v
  map_add' _ _ := neg_add _ _
  map_smul' c v := by simp [smul_neg]
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Fiberwise negation homeomorphism on `PUnit × (Fin 1 → ℝ)`. -/
private def negHomeo : (PUnit × (Fin 1 → ℝ)) ≃ₜ (PUnit × (Fin 1 → ℝ)) where
  toFun p := (p.1, negCLE p.2)
  invFun p := (p.1, negCLE p.2)
  left_inv := fun ⟨_, v⟩ => Prod.ext rfl (neg_neg v)
  right_inv := fun ⟨_, v⟩ => Prod.ext rfl (neg_neg v)
  continuous_toFun := continuous_fst.prodMk (continuous_neg.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_neg.comp continuous_snd)

private lemma negMap_continuous :
    Continuous (OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2))) :=
  negHomeo.onePointCongr.continuous

private lemma E1_negMap (x : OnePoint (PUnit × (Fin 1 → ℝ))) :
    E1 (OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2)) x) =
      OnePoint.map (fun t : ℝ => -t) (E1 x) := by
  cases x with
  | infty => rfl
  | coe p =>
    change OnePoint.some (eR (p.1, -p.2)) = OnePoint.some (-(eR p))
    rfl

/-! ### Continuous inversion maps between `OnePoint ℝ \ {-c}` and `ℝ` -/

private noncomputable def invOP (c : ℝ) : OnePoint ℝ → ℝ
  | OnePoint.infty => 0
  | OnePoint.some t => 1 / (t + c)

private noncomputable def invOPSymm (c : ℝ) (x : ℝ) : OnePoint ℝ :=
  if x = 0 then OnePoint.infty else OnePoint.some (1 / x - c)

private lemma continuousAt_invOP_coe (c t : ℝ) (ht : t + c ≠ 0) :
    ContinuousAt (invOP c) (OnePoint.some t) := by
  rw [ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
  change Filter.Tendsto (fun y : ℝ => 1 / (y + c)) (nhds t) (nhds (1 / (t + c)))
  exact continuousAt_const.div (continuousAt_id.add continuousAt_const) ht

private lemma continuousAt_invOP_infty (c : ℝ) :
    ContinuousAt (invOP c) OnePoint.infty := by
  rw [ContinuousAt, OnePoint.nhds_infty_eq, Filter.tendsto_sup]
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_map'_iff, Filter.coclosedCompact_eq_cocompact, Metric.tendsto_nhds]
    intro ε hε
    let R : ℝ := |c| + 1 / ε + 1
    have hK : IsCompact (Metric.closedBall (0 : ℝ) R) := isCompact_closedBall 0 R
    refine Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨_, hK, Set.Subset.rfl⟩) fun y hy => ?_
    change dist (1 / (y + c)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_div, abs_one]
    have hygt : R < |y| := by
      have : ¬ |y| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
      linarith
    have htri : |y| ≤ |y + c| + |c| := by
      have := abs_add_le (y + c) (-c)
      simpa using this
    have hyc_gt : 1 / ε < |y + c| := by linarith
    have hyc_pos : 0 < |y + c| := lt_trans (by positivity) hyc_gt
    rw [div_lt_iff₀ hyc_pos]
    have h1 := (div_lt_iff₀ hε).mp hyc_gt
    linarith
  · exact tendsto_pure_nhds (invOP c) OnePoint.infty

private lemma continuous_invOPSymm (c : ℝ) : Continuous (invOPSymm c) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, invOPSymm, if_pos rfl]
    rw [tendsto_nhds]
    intro s hs hinf
    have hK : IsCompact ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' s)ᶜ :=
      ((OnePoint.isOpen_iff_of_mem hinf).mp hs).2
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let δ : ℝ := 1 / (|R| + |c| + 2)
    have hδ : 0 < δ := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hδ) fun y hy => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    by_cases hy0 : y = 0
    · change invOPSymm c y ∈ s
      dsimp only [invOPSymm]
      rw [if_pos hy0]
      exact hinf
    · change invOPSymm c y ∈ s
      dsimp only [invOPSymm]
      rw [if_neg hy0]
      by_contra hnot
      have hmem : 1 / y - c ∈ ((OnePoint.some : ℝ → OnePoint ℝ) ⁻¹' s)ᶜ := hnot
      have hbd : |1 / y - c| ≤ R := by
        have h1 := hR hmem
        simpa [Metric.mem_closedBall, Real.dist_eq] using h1
      have hypos : 0 < |y| := abs_pos.mpr hy0
      have hden : 0 < |R| + |c| + 2 := by positivity
      have hinv_gt : |R| + |c| + 2 < 1 / |y| := by
        rw [lt_div_iff₀ hypos]
        have hmul := (lt_div_iff₀ hden).mp hy
        linarith
      have htri : |1 / y| ≤ |1 / y - c| + |c| := by
        have := abs_add_le (1 / y - c) c
        simpa [sub_add_cancel] using this
      have habs_inv : |1 / y| = 1 / |y| := by simp [abs_div]
      have hRle : R ≤ |R| := le_abs_self R
      linarith
  · have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
    have hev : invOPSymm c =ᶠ[nhds x] fun y => OnePoint.some (1 / y - c) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => if_neg hy
    have hcont : ContinuousAt (fun y : ℝ => OnePoint.some (1 / y - c)) x :=
      OnePoint.continuous_coe.continuousAt.comp
        ((continuousAt_const.div continuousAt_id hx).sub continuousAt_const)
    exact hcont.congr hev.symm

private lemma invOPSymm_invOP {c : ℝ} {z : OnePoint ℝ} (hz : z ≠ OnePoint.some (-c)) :
    invOPSymm c (invOP c z) = z := by
  cases z with
  | infty =>
    simp [invOP, invOPSymm]
  | coe t =>
    have htc : t + c ≠ 0 := by
      intro h0
      apply hz
      congr 1
      linarith
    have hinv : 1 / (t + c) ≠ 0 := one_div_ne_zero htc
    change invOPSymm c (1 / (t + c)) = OnePoint.some t
    rw [invOPSymm, if_neg hinv]
    congr 1
    field_simp [htc]
    ring

private lemma invOPSymm_ne {c : ℝ} (x : ℝ) : invOPSymm c x ≠ OnePoint.some (-c) := by
  by_cases hx : x = 0
  · simp [invOPSymm, hx]
  · simp only [invOPSymm, if_neg hx]
    intro heq
    have h1 : 1 / x - c = -c := OnePoint.coe_injective heq
    have h2 : 1 / x = 0 := by linarith
    exact one_div_ne_zero hx h2

/-! ### Open cover `U, V` of `onePointPt (PUnit × (Fin 1 → ℝ))` and pointed homotopies -/

private lemma compl_singleton_contractible (a : ℝ) :
    let X₀ : PointedSpace := onePointPt ℝ
    let W : Set (OnePoint ℝ) := {OnePoint.some a}ᶜ
    have hpt : X₀.pt ∈ W := OnePoint.infty_ne_coe a
    PointedHomotopic (PointedMap.id (subPt X₀ W hpt))
      ⟨ContinuousMap.const _ (subPt X₀ W hpt).pt, rfl⟩ := by
  intro X₀ W hpt
  have hphi_cont : Continuous (fun u : W => invOP (-a) u.1) := by
    rw [continuous_iff_continuousAt]
    intro ⟨z, hz⟩
    have hca : ContinuousAt (invOP (-a)) z := by
      cases z with
      | infty => exact continuousAt_invOP_infty (-a)
      | coe t =>
        have htc : t + (-a) ≠ 0 := by
          intro h0
          apply hz
          simp only [Set.mem_singleton_iff]
          congr 1
          linarith
        exact continuousAt_invOP_coe (-a) t htc
    exact ContinuousAt.comp (g := invOP (-a)) (f := Subtype.val) hca continuous_subtype_val.continuousAt
  let Hfun : unitInterval × W → W := fun p =>
    ⟨invOPSymm (-a) ((1 - (p.1 : ℝ)) * invOP (-a) p.2.1), by
      have hne := invOPSymm_ne (c := -a) ((1 - (p.1 : ℝ)) * invOP (-a) p.2.1)
      change invOPSymm (-a) ((1 - (p.1 : ℝ)) * invOP (-a) p.2.1) ≠ OnePoint.some a
      simpa using hne⟩
  have hH_cont : Continuous Hfun :=
    ((continuous_invOPSymm (-a)).comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hphi_cont.comp continuous_snd)))).subtype_mk _
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, ?_⟩
  · intro u
    apply Subtype.ext
    change invOPSymm (-a) ((1 - (0 : ℝ)) * invOP (-a) u.1) = u.1
    rw [sub_zero, one_mul]
    have hu : u.1 ≠ OnePoint.some a := u.2
    have hne : u.1 ≠ OnePoint.some (-(-a)) := by simpa using hu
    exact invOPSymm_invOP hne
  · intro u
    apply Subtype.ext
    change invOPSymm (-a) ((1 - (1 : ℝ)) * invOP (-a) u.1) = OnePoint.infty
    simp [invOPSymm]
  · intro s
    apply Subtype.ext
    change invOPSymm (-a) ((1 - (s : ℝ)) * invOP (-a) OnePoint.infty) = OnePoint.infty
    simp [invOP, invOPSymm]

private abbrev X₀ : PointedSpace := onePointPt ℝ
private abbrev U₀ : Set (OnePoint ℝ) := {OnePoint.some (-1 : ℝ)}ᶜ
private abbrev V₀ : Set (OnePoint ℝ) := {OnePoint.some (1 : ℝ)}ᶜ
private lemma hpt₀ : X₀.pt ∈ U₀ ∩ V₀ :=
  ⟨OnePoint.infty_ne_coe (-1), OnePoint.infty_ne_coe 1⟩

private lemma negMap₀_mem (u : (U₀ ∩ V₀ : Set (OnePoint ℝ))) :
    OnePoint.map (fun t : ℝ => -t) u.1 ∈ U₀ ∩ V₀ := by
  rcases u with ⟨z, hzU, hzV⟩
  cases z with
  | infty => exact ⟨OnePoint.infty_ne_coe (-1), OnePoint.infty_ne_coe 1⟩
  | coe t =>
    simp only [U₀, V₀] at hzU hzV ⊢
    constructor
    · intro h; apply hzV; congr 1
      have := OnePoint.coe_injective h; linarith
    · intro h; apply hzU; congr 1
      have := OnePoint.coe_injective h; linarith

private abbrev negMap₀ : PointedMap (subPt X₀ (U₀ ∩ V₀) hpt₀) (subPt X₀ (U₀ ∩ V₀) hpt₀) where
  toFun := ⟨fun u => ⟨OnePoint.map (fun t : ℝ => -t) u.1, negMap₀_mem u⟩,
    ((Homeomorph.neg ℝ).onePointCongr.continuous.comp continuous_subtype_val).subtype_mk negMap₀_mem⟩
  map_pt := rfl

/-- On `OnePoint ℝ \ {-1, 1}`, negation `t ↦ -t` is pointed-homotopic to the identity. -/
private lemma inter_neg_homotopic :
    PointedHomotopic (PointedMap.id (subPt X₀ (U₀ ∩ V₀) hpt₀)) negMap₀ := by
  let C0 : Set (U₀ ∩ V₀ : Set (OnePoint ℝ)) :=
    {u | ∃ t : ℝ, u.1 = OnePoint.some t ∧ |t| < 1}
  let Cinf : Set (U₀ ∩ V₀ : Set (OnePoint ℝ)) :=
    {u | u.1 = OnePoint.infty ∨ ∃ t : ℝ, u.1 = OnePoint.some t ∧ 1 < |t|}
  have hC0_open : IsOpen C0 := by
    have h1 : IsOpen ((OnePoint.some : ℝ → OnePoint ℝ) '' Metric.ball (0 : ℝ) 1) :=
      OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball
    have hpre : C0 = Subtype.val ⁻¹' ((OnePoint.some : ℝ → OnePoint ℝ) '' Metric.ball (0 : ℝ) 1) := by
      ext u
      simp only [C0, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_image, Metric.mem_ball,
        Real.dist_eq, sub_zero]
      constructor
      · rintro ⟨t, ht, hlt⟩; exact ⟨t, hlt, ht.symm⟩
      · rintro ⟨t, hlt, ht⟩; exact ⟨t, ht.symm, hlt⟩
    rw [hpre]
    exact h1.preimage continuous_subtype_val
  have hCinf_open : IsOpen Cinf := by
    have h1 : IsOpen (((OnePoint.some : ℝ → OnePoint ℝ) '' Set.Icc (-1 : ℝ) 1)ᶜ) :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩
    have hpre : Cinf = Subtype.val ⁻¹' (((OnePoint.some : ℝ → OnePoint ℝ) '' Set.Icc (-1 : ℝ) 1)ᶜ) := by
      ext ⟨z, hzU, hzV⟩
      cases z with
      | infty =>
        simp [Cinf]
      | coe t =>
        have ht1 : t ≠ -1 := fun h => hzU (by simp [h])
        have ht2 : t ≠ 1 := fun h => hzV (by simp [h])
        simp only [Cinf, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_image,
          Set.mem_Icc, OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
        constructor
        · rintro ⟨t', htt', hgt⟩ ⟨s, ⟨hs1, hs2⟩, hst⟩
          subst htt'; subst hst
          have := abs_le.mpr ⟨hs1, hs2⟩
          linarith
        · intro hnot
          refine ⟨t, rfl, ?_⟩
          by_contra hle
          push_neg at hle
          have habs : |t| ≤ 1 := hle
          have hIcc : -1 ≤ t ∧ t ≤ 1 := abs_le.mp habs
          exact hnot ⟨t, hIcc, rfl⟩
    rw [hpre]
    exact h1.preimage continuous_subtype_val
  -- Define raw homotopy on `unitInterval × (U₀ ∩ V₀) → OnePoint ℝ`
  let H0 : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) → OnePoint ℝ := fun p =>
    match p.2.1 with
    | OnePoint.infty => OnePoint.infty
    | OnePoint.some t => OnePoint.some ((1 - 2 * (p.1 : ℝ)) * t)
  let Hinf : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) → OnePoint ℝ := fun p =>
    invOPSymm 0 ((1 - 2 * (p.1 : ℝ)) * invOP 0 p.2.1)
  classical
  let Hraw : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) → OnePoint ℝ := fun p =>
    if p.2 ∈ C0 then H0 p else Hinf p
  have hHraw_mem : ∀ p, Hraw p ∈ U₀ ∩ V₀ := by
    intro ⟨s, u⟩
    have hs1 : |1 - 2 * (s : ℝ)| ≤ 1 := by
      have h0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
      have h1 : (s : ℝ) ≤ 1 := s.2.2
      rw [abs_le]
      constructor <;> linarith
    by_cases hu : u ∈ C0
    · simp only [Hraw, if_pos hu, H0]
      rcases hu with ⟨t, ht, hlt⟩
      rw [ht]
      have hprod : |(1 - 2 * (s : ℝ)) * t| < 1 := by
        rw [abs_mul]
        calc |1 - 2 * (s : ℝ)| * |t| ≤ 1 * |t| :=
              mul_le_mul_of_nonneg_right hs1 (abs_nonneg t)
          _ = |t| := one_mul _
          _ < 1 := hlt
      simp only [U₀, V₀, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · intro h; have := OnePoint.coe_injective h; rw [this] at hprod; norm_num at hprod
      · intro h; have := OnePoint.coe_injective h; rw [this] at hprod; norm_num at hprod
    · simp only [Hraw, if_neg hu, Hinf]
      rcases u with ⟨z, hzU, hzV⟩
      cases z with
      | infty => simp [invOP, invOPSymm, U₀, V₀]
      | coe t =>
        have hgt : 1 < |t| := by
          by_contra hle
          push_neg at hle
          have ht1 : t ≠ -1 := fun h => hzU (by simp [h])
          have ht2 : t ≠ 1 := fun h => hzV (by simp [h])
          have hlt : |t| < 1 := by
            by_cases h0 : 0 ≤ t
            · rw [abs_of_nonneg h0] at hle ⊢; exact lt_of_le_of_ne hle ht2
            · push_neg at h0; rw [abs_of_neg h0] at hle ⊢
              have : -t ≠ 1 := fun h => ht1 (by linarith)
              exact lt_of_le_of_ne hle this
          exact hu ⟨t, rfl, hlt⟩
        have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at hgt; linarith
        by_cases hcoef : (1 - 2 * (s : ℝ)) * invOP 0 (OnePoint.some t) = 0
        · simp [invOPSymm, hcoef, U₀, V₀]
        · simp only [invOPSymm, if_neg hcoef, sub_zero, U₀, V₀, Set.mem_inter_iff,
            Set.mem_compl_iff, Set.mem_singleton_iff]
          have hval_lt : |(1 - 2 * (s : ℝ)) * invOP 0 (OnePoint.some t)| < 1 := by
            simp only [invOP, add_zero, abs_mul, abs_div, abs_one]
            have hinv_lt : 1 / |t| < 1 := by
              rw [div_lt_one (by linarith)]
              exact hgt
            calc |1 - 2 * (s : ℝ)| * (1 / |t|) ≤ 1 * (1 / |t|) :=
                  mul_le_mul_of_nonneg_right hs1 (by positivity)
              _ = 1 / |t| := one_mul _
              _ < 1 := hinv_lt
          have hinv_gt : 1 < |1 / ((1 - 2 * (s : ℝ)) * invOP 0 (OnePoint.some t))| := by
            rw [abs_div, abs_one, one_lt_div (abs_pos.mpr hcoef)]
            exact hval_lt
          constructor
          · intro h; have := OnePoint.coe_injective h; rw [this] at hinv_gt; norm_num at hinv_gt
          · intro h; have := OnePoint.coe_injective h; rw [this] at hinv_gt; norm_num at hinv_gt
  have hHraw_cont : Continuous Hraw := by
    rw [continuous_iff_continuousAt]
    intro ⟨s, u⟩
    by_cases hu0 : u ∈ C0
    · have hnbd : (Set.univ ×ˢ C0 : Set (unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)))) ∈ nhds (s, u) :=
        (isOpen_univ.prod hC0_open).mem_nhds ⟨trivial, hu0⟩
      have hev : Hraw =ᶠ[nhds (s, u)] H0 :=
        Filter.eventually_of_mem hnbd fun p hp => if_pos hp.2
      -- On `C0`, `p.2.1 = OnePoint.some t`, so `H0` is continuous at `(s, u)`
      rcases hu0 with ⟨t, ht, hlt⟩
      have hH0_cont : ContinuousAt H0 (s, u) := by
        -- Use `t_extract : OnePoint ℝ → ℝ` sending `some t ↦ t` and `infty ↦ 0`
        let f0 : OnePoint ℝ → ℝ := fun z => match z with
          | OnePoint.infty => 0
          | OnePoint.some r => r
        have hf0_ca : ContinuousAt f0 u.1 := by
          rw [ht, ContinuousAt, OnePoint.nhds_coe_eq, Filter.tendsto_map'_iff]
          exact continuousAt_id
        have hcomp : ContinuousAt (fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) =>
            OnePoint.some ((1 - 2 * (p.1 : ℝ)) * f0 p.2.1)) (s, u) := by
          refine OnePoint.continuous_coe.continuousAt.comp ?_
          have h1 : ContinuousAt (fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) =>
              1 - 2 * (p.1 : ℝ)) (s, u) :=
            (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousAt
          have h2 : ContinuousAt (fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) => f0 p.2.1) (s, u) :=
            ContinuousAt.comp (g := f0) (f := fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) => p.2.1)
              hf0_ca (continuous_subtype_val.comp continuous_snd).continuousAt
          exact h1.mul h2
        refine hcomp.congr (Filter.eventually_of_mem hnbd fun p hp => ?_)
        rcases hp.2 with ⟨t', ht', _⟩
        simp only [H0, f0, ht']
      exact hH0_cont.congr hev.symm
    · have huinf : u ∈ Cinf := by
        rcases u with ⟨z, hzU, hzV⟩
        cases z with
        | infty => exact Or.inl rfl
        | coe t =>
          right; refine ⟨t, rfl, ?_⟩
          by_contra hle; push_neg at hle
          have ht1 : t ≠ -1 := fun h => hzU (by simp [h])
          have ht2 : t ≠ 1 := fun h => hzV (by simp [h])
          have hlt : |t| < 1 := by
            by_cases h0 : 0 ≤ t
            · rw [abs_of_nonneg h0] at hle ⊢; exact lt_of_le_of_ne hle ht2
            · push_neg at h0; rw [abs_of_neg h0] at hle ⊢
              exact lt_of_le_of_ne hle (fun h => ht1 (by linarith))
          exact hu0 ⟨t, rfl, hlt⟩
      have hnbd : (Set.univ ×ˢ Cinf : Set (unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)))) ∈ nhds (s, u) :=
        (isOpen_univ.prod hCinf_open).mem_nhds ⟨trivial, huinf⟩
      have hev : Hraw =ᶠ[nhds (s, u)] Hinf := by
        refine Filter.eventually_of_mem hnbd fun p hp => ?_
        have hnot : p.2 ∉ C0 := by
          rintro ⟨t, ht, hlt⟩
          rcases hp.2 with hinf' | ⟨t', ht', hgt⟩
          · rw [ht] at hinf'; exact OnePoint.coe_ne_infty t hinf'
          · rw [ht] at ht'; have := OnePoint.coe_injective ht'; subst this; linarith
        exact if_neg hnot
      have hinv0_ca : ContinuousAt (invOP 0) u.1 := by
        rcases huinf with hinf' | ⟨t, ht, hgt⟩
        · rw [hinf']; exact continuousAt_invOP_infty 0
        · rw [ht]; exact continuousAt_invOP_coe 0 t (by
            have : t ≠ 0 := fun h => by rw [h, abs_zero] at hgt; linarith
            simpa using this)
      have hHinf_cont : ContinuousAt Hinf (s, u) := by
        refine (continuous_invOPSymm 0).continuousAt.comp ?_
        have h1 : ContinuousAt (fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) =>
            1 - 2 * (p.1 : ℝ)) (s, u) :=
          (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousAt
        have h2 : ContinuousAt (fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) => invOP 0 p.2.1) (s, u) :=
          ContinuousAt.comp (g := invOP 0) (f := fun p : unitInterval × (U₀ ∩ V₀ : Set (OnePoint ℝ)) => p.2.1)
            hinv0_ca (continuous_subtype_val.comp continuous_snd).continuousAt
        exact h1.mul h2
      exact hHinf_cont.congr hev.symm
  refine ⟨⟨fun p => ⟨Hraw p, hHraw_mem p⟩, hHraw_cont.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro (u : (U₀ ∩ V₀ : Set (OnePoint ℝ)))
    apply Subtype.ext
    change Hraw (0, u) = u.1
    by_cases hu : u ∈ C0
    · simp only [Hraw, if_pos hu, H0]
      rcases hu with ⟨t, ht, _⟩
      rw [ht]
      simp
    · simp only [Hraw, if_neg hu, Hinf]
      have hne : u.1 ≠ OnePoint.some (-(0 : ℝ)) := by
        intro h0
        apply hu
        refine ⟨0, ?_, by norm_num⟩
        simpa using h0
      have h1 : (1 - 2 * ((0 : unitInterval) : ℝ)) * invOP 0 u.1 = invOP 0 u.1 := by simp
      rw [h1]
      exact invOPSymm_invOP hne
  · intro (u : (U₀ ∩ V₀ : Set (OnePoint ℝ)))
    apply Subtype.ext
    change Hraw (1, u) = OnePoint.map (fun t : ℝ => -t) u.1
    by_cases hu : u ∈ C0
    · simp only [Hraw, if_pos hu, H0]
      rcases hu with ⟨t, ht, _⟩
      rw [ht]
      change OnePoint.some ((1 - 2 * (1 : ℝ)) * t) = OnePoint.some (-t)
      congr 1; ring
    · simp only [Hraw, if_neg hu, Hinf]
      rcases u with ⟨z, hzU, hzV⟩
      cases z with
      | infty => simp [invOP, invOPSymm]
      | coe t =>
        have ht0 : t ≠ 0 := by
          intro h0; apply hu; exact ⟨0, congrArg OnePoint.some h0, by norm_num⟩
        have hval : (1 - 2 * ((1 : unitInterval) : ℝ)) * invOP 0 (OnePoint.some t) = -(1 / t) := by
          simp [invOP]; ring
        rw [hval]
        have hne : -(1 / t) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero ht0)
        simp only [invOPSymm, if_neg hne, sub_zero]
        change OnePoint.some (1 / -(1 / t)) = OnePoint.some (-t)
        congr 1
        field_simp [ht0]
  · intro s
    apply Subtype.ext
    change Hraw (s, ⟨OnePoint.infty, hpt₀⟩) = OnePoint.infty
    have hnot : (⟨OnePoint.infty, hpt₀⟩ : (U₀ ∩ V₀ : Set (OnePoint ℝ))) ∉ C0 := by
      rintro ⟨t, ht, _⟩
      exact (OnePoint.coe_ne_infty t) ht.symm
    simp [Hraw, if_neg hnot, Hinf, invOP, invOPSymm]

/-- Transporting `PointedHomotopic` across a pointed homeomorphism. -/
private lemma pointedHomotopic_conj {A B : PointedSpace}
    (e : A.carrier ≃ₜ B.carrier) (he : e A.pt = B.pt)
    {f g : PointedMap B B} (hfg : PointedHomotopic f g) :
    let ePt : PointedMap A B := ⟨⟨e, e.continuous⟩, he⟩
    let eSymmPt : PointedMap B A :=
      ⟨⟨e.symm, e.symm.continuous⟩, by change e.symm B.pt = A.pt; rw [← he, e.symm_apply_apply]⟩
    PointedHomotopic ((eSymmPt.comp f).comp ePt) ((eSymmPt.comp g).comp ePt) := by
  intro ePt eSymmPt
  rcases hfg with ⟨h, h0, h1, hpt⟩
  refine ⟨⟨fun p => e.symm (h (p.1, e p.2)),
    e.symm.continuous.comp (h.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩,
    ?_, ?_, ?_⟩
  · intro x; exact congrArg e.symm (h0 (e x))
  · intro x; exact congrArg e.symm (h1 (e x))
  · intro s
    change e.symm (h (s, e A.pt)) = A.pt
    rw [he, hpt s, ← he, e.symm_apply_apply]

private lemma main_proof :
    ∀ (H : ReducedCohomologyTheory),
      (2 : H.coeff) ≠ 0 →
      ¬ Nonempty (ThomClassChoice H) := by
  intro H h2 ⟨T⟩
  let X : PointedSpace := onePointPt (PUnit × (Fin 1 → ℝ))
  let U : Set X.carrier := E1 ⁻¹' U₀
  let V : Set X.carrier := E1 ⁻¹' V₀
  have hUo₀ : IsOpen U₀ := isOpen_compl_singleton
  have hVo₀ : IsOpen V₀ := isOpen_compl_singleton
  have hUo : IsOpen U := hUo₀.preimage E1.continuous
  have hVo : IsOpen V := hVo₀.preimage E1.continuous
  have hUV : U ∪ V = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    change E1 x ≠ OnePoint.some (-1 : ℝ) ∨ E1 x ≠ OnePoint.some (1 : ℝ)
    by_contra h
    push Not at h
    have h1 : (-1 : ℝ) = 1 := OnePoint.coe_injective (h.1.symm.trans h.2)
    norm_num at h1
  have hpt : X.pt ∈ U ∩ V :=
    ⟨by change E1 OnePoint.infty ≠ OnePoint.some (-1 : ℝ); simp [E1_infty],
     by change E1 OnePoint.infty ≠ OnePoint.some (1 : ℝ); simp [E1_infty]⟩
  have hVU : V ∪ U = Set.univ := by rw [Set.union_comm]; exact hUV
  -- Fiberwise negation pointed map on `X`
  let negMap : PointedMap X X :=
    ⟨⟨OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2)), negMap_continuous⟩, rfl⟩
  let lam : H.H 1 X := T.thom PUnit 1
  have hneg_lam : H.map negMap lam = lam :=
    T.thom_pullback PUnit PUnit 1 (ContinuousMap.id PUnit) (fun _ => negCLE) negMap_continuous
  -- `U` is pointed-contractible
  have hU_contr : PointedHomotopic (PointedMap.id (subPt X U hpt.1))
      ⟨ContinuousMap.const (subPt X U hpt.1).carrier (subPt X U hpt.1).pt, rfl⟩ := by
    let eU : (subPt X U hpt.1).carrier ≃ₜ (subPt X₀ U₀ hpt₀.1).carrier :=
      { toFun := fun u => ⟨E1 u.1, u.2⟩
        invFun := fun u => ⟨E1.symm (u.1 : OnePoint ℝ), by
          have heq := E1.apply_symm_apply (u.1 : OnePoint ℝ)
          show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ U₀
          exact heq.symm ▸ u.2⟩
        left_inv := fun u => Subtype.ext (E1.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (E1.apply_symm_apply u.1)
        continuous_toFun := (E1.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2)
        continuous_invFun := (E1.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u => by
          have heq := E1.apply_symm_apply (u.1 : OnePoint ℝ)
          show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ U₀
          exact heq.symm ▸ u.2) }
    have h0 := compl_singleton_contractible (-1 : ℝ)
    have heU_pt : eU (subPt X U hpt.1).pt = (subPt X₀ U₀ hpt₀.1).pt := Subtype.ext E1_infty
    have hconj := pointedHomotopic_conj eU heU_pt h0
    rcases hconj with ⟨h, h0', h1', hpt'⟩
    refine ⟨h, ?_, ?_, hpt'⟩
    · intro x
      exact (h0' x).trans (eU.left_inv x)
    · intro x
      exact (h1' x).trans ((congrArg eU.symm heU_pt.symm).trans (eU.left_inv (subPt X U hpt.1).pt))
  -- `V` is pointed-contractible
  have hV_contr : PointedHomotopic (PointedMap.id (subPt X V hpt.2))
      ⟨ContinuousMap.const (subPt X V hpt.2).carrier (subPt X V hpt.2).pt, rfl⟩ := by
    let eV : (subPt X V hpt.2).carrier ≃ₜ (subPt X₀ V₀ hpt₀.2).carrier :=
      { toFun := fun u => ⟨E1 u.1, u.2⟩
        invFun := fun u => ⟨E1.symm (u.1 : OnePoint ℝ), by
          have heq := E1.apply_symm_apply (u.1 : OnePoint ℝ)
          show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ V₀
          exact heq.symm ▸ u.2⟩
        left_inv := fun u => Subtype.ext (E1.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (E1.apply_symm_apply u.1)
        continuous_toFun := (E1.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2)
        continuous_invFun := (E1.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u => by
          have heq := E1.apply_symm_apply (u.1 : OnePoint ℝ)
          show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ V₀
          exact heq.symm ▸ u.2) }
    have h0 := compl_singleton_contractible (1 : ℝ)
    have heV_pt : eV (subPt X V hpt.2).pt = (subPt X₀ V₀ hpt₀.2).pt := Subtype.ext E1_infty
    have hconj := pointedHomotopic_conj eV heV_pt h0
    rcases hconj with ⟨h, h0', h1', hpt'⟩
    refine ⟨h, ?_, ?_, hpt'⟩
    · intro x
      exact (h0' x).trans (eV.left_inv x)
    · intro x
      exact (h1' x).trans ((congrArg eV.symm heV_pt.symm).trans (eV.left_inv (subPt X V hpt.2).pt))
  -- Mayer-Vietoris exactness lifts `lam` to `α ∈ H^0(U ∩ V)`
  have hlamU : H.map (subInclPt X U hpt.1) lam = 0 :=
    H.vanish_contractible 1 (subPt X U hpt.1) hU_contr (H.map (subInclPt X U hpt.1) lam)
  have hlamV : H.map (subInclPt X V hpt.2) lam = 0 :=
    H.vanish_contractible 1 (subPt X V hpt.2) hV_contr (H.map (subInclPt X V hpt.2) lam)
  obtain ⟨α, hα⟩ := H.mv_exact 0 X U V hUo hVo hUV hpt lam hlamU hlamV
  -- `negMap` maps `V` into `U` and `U` into `V`
  have hfU : ∀ x ∈ V, negMap.toFun x ∈ U := by
    intro (x : OnePoint (PUnit × (Fin 1 → ℝ))) hx
    change E1 (OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2)) x) ∈ U₀
    rw [E1_negMap x]
    change E1 x ∈ V₀ at hx
    cases hEx : E1 x with
    | infty => simp [U₀]
    | coe t =>
      rw [hEx] at hx
      simp only [U₀, V₀, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro h
      apply hx
      congr 1
      have := OnePoint.coe_injective h
      linarith
  have hfV : ∀ x ∈ U, negMap.toFun x ∈ V := by
    intro (x : OnePoint (PUnit × (Fin 1 → ℝ))) hx
    change E1 (OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2)) x) ∈ V₀
    rw [E1_negMap x]
    change E1 x ∈ U₀ at hx
    cases hEx : E1 x with
    | infty => simp [V₀]
    | coe t =>
      rw [hEx] at hx
      simp only [U₀, V₀, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
      intro h
      apply hx
      congr 1
      have := OnePoint.coe_injective h
      linarith
  -- Naturality + antisymmetry of `mv_delta`
  have hnat := H.mv_natural 0 negMap V U U V hVo hUo hVU ⟨hpt.2, hpt.1⟩ hUo hVo hUV hpt hfU hfV α
  let negVU : PointedMap (subPt X (V ∩ U) ⟨hpt.2, hpt.1⟩) (subPt X (U ∩ V) hpt) :=
    { toFun := ⟨fun x => ⟨negMap.toFun x.1, hfU x.1 x.2.1, hfV x.1 x.2.2⟩,
        (negMap.toFun.continuous.comp continuous_subtype_val).subtype_mk
          (fun x => ⟨hfU x.1 x.2.1, hfV x.1 x.2.2⟩)⟩
      map_pt := Subtype.ext negMap.map_pt }
  have hswap := H.mv_swap 0 X U V hUo hVo hUV hpt (H.map negVU α)
  -- `negVU.comp (interSwapPt X U V hpt)` is pointed-homotopic to `id` on `U ∩ V`
  have hUV_hom : PointedHomotopic (PointedMap.id (subPt X (U ∩ V) hpt))
      (negVU.comp (interSwapPt X U V hpt)) := by
    let eUV : (subPt X (U ∩ V) hpt).carrier ≃ₜ (subPt X₀ (U₀ ∩ V₀) hpt₀).carrier :=
      { toFun := fun u => ⟨E1 u.1, u.2⟩
        invFun := fun u => ⟨E1.symm (u.1 : OnePoint ℝ), by
          have heq : E1 (E1.symm (u.1 : OnePoint ℝ)) = (u.1 : OnePoint ℝ) :=
            E1.apply_symm_apply (u.1 : OnePoint ℝ)
          exact ⟨by show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ U₀; exact heq.symm ▸ u.2.1,
                 by show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ V₀; exact heq.symm ▸ u.2.2⟩⟩
        left_inv := fun u => Subtype.ext (E1.symm_apply_apply u.1)
        right_inv := fun u => Subtype.ext (E1.apply_symm_apply u.1)
        continuous_toFun := (E1.continuous.comp continuous_subtype_val).subtype_mk (fun u => u.2)
        continuous_invFun := (E1.symm.continuous.comp continuous_subtype_val).subtype_mk (fun u => by
          have heq : E1 (E1.symm (u.1 : OnePoint ℝ)) = (u.1 : OnePoint ℝ) :=
            E1.apply_symm_apply (u.1 : OnePoint ℝ)
          exact ⟨by show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ U₀; exact heq.symm ▸ u.2.1,
                 by show E1 (E1.symm (u.1 : OnePoint ℝ)) ∈ V₀; exact heq.symm ▸ u.2.2⟩) }
    have heUV_pt : eUV (subPt X (U ∩ V) hpt).pt = (subPt X₀ (U₀ ∩ V₀) hpt₀).pt :=
      Subtype.ext E1_infty
    have hconj := pointedHomotopic_conj eUV heUV_pt inter_neg_homotopic
    rcases hconj with ⟨h, h0', h1', hpt'⟩
    refine ⟨h, ?_, ?_, hpt'⟩
    · intro x
      exact (h0' x).trans (eUV.left_inv x)
    · intro x
      apply Subtype.ext
      let y : OnePoint (PUnit × (Fin 1 → ℝ)) := x.1
      have hstep : ((h (1, x)).1 : OnePoint (PUnit × (Fin 1 → ℝ))) =
          E1.symm (OnePoint.map (fun t : ℝ => -t) (E1 y)) := congrArg Subtype.val (h1' x)
      exact hstep.trans ((congrArg E1.symm (E1_negMap y).symm).trans
        (E1.symm_apply_apply (OnePoint.map (fun p : PUnit × (Fin 1 → ℝ) => (p.1, negCLE p.2)) y)))
  have hact : H.map (interSwapPt X U V hpt) (H.map negVU α) = α := by
    rw [← H.map_comp negVU (interSwapPt X U V hpt) α]
    rw [← H.map_homotopic hUV_hom α, H.map_id α]
  have hlam_eq_neg : lam = -lam := by
    calc lam = H.map negMap lam := hneg_lam.symm
      _ = H.map negMap (H.mv_delta 0 X U V hUo hVo hUV hpt α) := by rw [hα]
      _ = H.mv_delta 0 X V U hVo hUo hVU ⟨hpt.2, hpt.1⟩ (H.map negVU α) := hnat
      _ = -H.mv_delta 0 X U V hUo hVo hUV hpt
            (H.map (interSwapPt X U V hpt) (H.map negVU α)) := hswap
      _ = -H.mv_delta 0 X U V hUo hVo hUV hpt α := by rw [hact]
      _ = -lam := by rw [hα]
  rcases T.thom_fiber_basis with ⟨e, he⟩
  have hsum : lam + lam = 0 := by
    conv_rhs => rw [← add_neg_cancel lam]
    exact congrArg (fun z => lam + z) hlam_eq_neg
  have he2 : e (2 : H.coeff) = 0 := by
    have htwo : (2 : H.coeff) = 1 + 1 := one_add_one_eq_two.symm
    rw [htwo, map_add, he]
    exact hsum
  have h20 : (2 : H.coeff) = 0 := e.injective (he2.trans (map_zero e).symm)
  exact h2 h20

end OMA.S_mo_425846_proof

theorem OMA.solution : type_of% @OMA.S_mo_425846.main :=
  OMA.S_mo_425846_proof.main_proof
