import OMAStatements.S_mo_475304

noncomputable section

namespace OMA.S_mo_475304

open Set Filter Topology
open scoped InnerProductSpace

/-! ## Self-Contained Calculus & Helper Lemmas -/

private lemma U_mul_apply {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (g h : G) (x : H) :
    U (g * h) x = U g (U h x) := by
  rw [map_mul]
  rfl

private lemma U_one_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    (1 : H ≃ₗᵢ[ℂ] H) x = x := rfl

private lemma hasDerivAt_clm_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) {f : ℝ → H} {v : H} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => A (f s)) (A v) t := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  have heq : (fun s => A (f s) - A (f t) - (s - t) • A v) =
      fun s => A (f s - f t - (s - t) • v) := by
    funext s
    rw [map_sub, map_sub, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  have hM : 0 < ‖A‖ + 1 := by positivity
  filter_upwards [hf.bound (div_pos hc hM)] with s hs
  calc ‖A (f s - f t - (s - t) • v)‖
      ≤ ‖A‖ * ‖f s - f t - (s - t) • v‖ := A.le_opNorm _
    _ ≤ (‖A‖ + 1) * (c / (‖A‖ + 1) * ‖s - t‖) :=
        mul_le_mul (by linarith) hs (norm_nonneg _) (by positivity)
    _ = c * ‖s - t‖ := by field_simp [ne_of_gt hM]

private lemma hasDerivAt_inner_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℝ → H} {u v : H} {t : ℝ} (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => ⟪f s, g s⟫_ℂ) (⟪u, g t⟫_ℂ + ⟪f t, v⟫_ℂ) t := by
  have hgc : ContinuousAt g t := hg.continuousAt
  rw [hasDerivAt_iff_isLittleO] at hf hg ⊢
  have heq : (fun s => ⟪f s, g s⟫_ℂ - ⟪f t, g t⟫_ℂ - (s - t) • (⟪u, g t⟫_ℂ + ⟪f t, v⟫_ℂ)) =
      fun s => ⟪f s - f t - (s - t) • u, g s⟫_ℂ +
               ⟪(s - t) • u, g s - g t⟫_ℂ +
               ⟪f t, g s - g t - (s - t) • v⟫_ℂ := by
    funext s
    simp only [inner_sub_left, inner_sub_right, ← Complex.coe_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, smul_add]
    abel
  rw [heq]
  have h1 : (fun s => ⟪f s - f t - (s - t) • u, g s⟫_ℂ) =o[𝓝 t] (fun s => s - t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hgb : ∀ᶠ s in 𝓝 t, ‖g s‖ ≤ ‖g t‖ + 1 := by
      have hball : ∀ᶠ s in 𝓝 t, dist (g s) (g t) < 1 :=
        hgc.tendsto (Metric.ball_mem_nhds (g t) zero_lt_one)
      filter_upwards [hball] with s hs
      rw [dist_eq_norm] at hs
      have := norm_sub_norm_le (g s) (g t)
      linarith
    have hM : 0 < ‖g t‖ + 1 := by positivity
    filter_upwards [hgb, hf.bound (div_pos hc hM)] with s hgs hfs
    calc ‖⟪f s - f t - (s - t) • u, g s⟫_ℂ‖
        ≤ ‖f s - f t - (s - t) • u‖ * ‖g s‖ := norm_inner_le_norm _ _
      _ ≤ (c / (‖g t‖ + 1) * ‖s - t‖) * (‖g t‖ + 1) :=
          mul_le_mul hfs hgs (norm_nonneg _) (by positivity)
      _ = c * ‖s - t‖ := by field_simp [ne_of_gt hM]
  have h2 : (fun s => ⟪(s - t) • u, g s - g t⟫_ℂ) =o[𝓝 t] (fun s => s - t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hM : 0 < ‖u‖ + 1 := by positivity
    have hgs : ∀ᶠ s in 𝓝 t, ‖g s - g t‖ < c / (‖u‖ + 1) := by
      have hball : ∀ᶠ s in 𝓝 t, dist (g s) (g t) < c / (‖u‖ + 1) :=
        hgc.tendsto (Metric.ball_mem_nhds (g t) (div_pos hc hM))
      filter_upwards [hball] with s hs
      rwa [dist_eq_norm] at hs
    filter_upwards [hgs] with s hs
    calc ‖⟪(s - t) • u, g s - g t⟫_ℂ‖
        ≤ ‖(s - t) • u‖ * ‖g s - g t‖ := norm_inner_le_norm _ _
      _ = (‖s - t‖ * ‖u‖) * ‖g s - g t‖ := by rw [norm_smul]
      _ ≤ (‖s - t‖ * (‖u‖ + 1)) * (c / (‖u‖ + 1)) := by
          apply mul_le_mul _ (le_of_lt hs) (norm_nonneg _) (by positivity)
          apply mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ = c * ‖s - t‖ := by field_simp [ne_of_gt hM]
  have h3 : (fun s => ⟪f t, g s - g t - (s - t) • v⟫_ℂ) =o[𝓝 t] (fun s => s - t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hM : 0 < ‖f t‖ + 1 := by positivity
    filter_upwards [hg.bound (div_pos hc hM)] with s hgs
    calc ‖⟪f t, g s - g t - (s - t) • v⟫_ℂ‖
        ≤ ‖f t‖ * ‖g s - g t - (s - t) • v‖ := norm_inner_le_norm _ _
      _ ≤ (‖f t‖ + 1) * (c / (‖f t‖ + 1) * ‖s - t‖) :=
          mul_le_mul (by linarith) hgs (norm_nonneg _) (by positivity)
      _ = c * ‖s - t‖ := by field_simp [ne_of_gt hM]
  exact (h1.add h2).add h3

private lemma is_const_of_hasDerivAt_zero_nonneg {ψ : ℝ → ℂ}
    (hψ : ∀ s, HasDerivAt ψ 0 s) {t : ℝ} (ht : 0 ≤ t) : ψ t = ψ 0 := by
  have hcont : Continuous ψ := continuous_iff_continuousAt.mpr fun s => (hψ s).continuousAt
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖ψ t - ψ 0‖ ≤ ε * t := by
    intro ε hε
    let S : Set ℝ := {r | r ∈ Icc 0 t ∧ ∀ s ∈ Icc 0 r, ‖ψ s - ψ 0‖ ≤ ε * s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_refl 0, ht⟩, fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      simp [hs0]⟩
    have hS_bdd : BddAbove S := ⟨t, fun r hr => hr.1.2⟩
    let c := sSup S
    have hc0 : 0 ≤ c := le_csSup hS_bdd h0S
    have hct : c ≤ t := csSup_le ⟨0, h0S⟩ fun r hr => hr.1.2
    have hc_mem : ∀ s ∈ Icc 0 c, ‖ψ s - ψ 0‖ ≤ ε * s := by
      intro s hs
      by_cases hsc : s < c
      · rcases exists_lt_of_lt_csSup ⟨0, h0S⟩ hsc with ⟨r, hrS, hsr⟩
        exact hrS.2 s ⟨hs.1, le_of_lt hsr⟩
      · have hseq : s = c := le_antisymm hs.2 (not_lt.mp hsc)
        subst hseq
        by_contra hgt
        push Not at hgt
        have hopen : IsOpen {x : ℝ | ε * x < ‖ψ x - ψ 0‖} :=
          isOpen_lt (continuous_const.mul continuous_id)
            ((hcont.sub continuous_const).norm)
        have hc_in : c ∈ {x : ℝ | ε * x < ‖ψ x - ψ 0‖} := hgt
        rcases Metric.isOpen_iff.mp hopen c hc_in with ⟨δ, hδ_pos, hball⟩
        have hlt : c - δ < c := by linarith
        rcases exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt with ⟨r, hrS, hrc⟩
        have hr_le : r ≤ c := le_csSup hS_bdd hrS
        have hr_ball : r ∈ Metric.ball c δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith
        have hr_gt : ε * r < ‖ψ r - ψ 0‖ := hball hr_ball
        have hr_le' : ‖ψ r - ψ 0‖ ≤ ε * r := hrS.2 r ⟨hrS.1.1, le_refl r⟩
        linarith
    have hct_eq : c = t := by
      by_contra hne
      have hclt : c < t := lt_of_le_of_ne hct hne
      have hd := (hasDerivAt_iff_isLittleO.mp (hψ c)).bound hε
      rcases Metric.eventually_nhds_iff.mp hd with ⟨δ, hδ_pos, hδ⟩
      let c' := min t (c + δ / 2)
      have hc'gt : c < c' := lt_min hclt (by linarith)
      have hc'S : c' ∈ S := by
        refine ⟨⟨le_trans hc0 (le_of_lt hc'gt), min_le_left _ _⟩, fun s hs => ?_⟩
        by_cases hsc : s ≤ c
        · exact hc_mem s ⟨hs.1, hsc⟩
        · have hcs : c < s := not_le.mp hsc
          have hs_dist : dist s c < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcs)]
            have : s ≤ c + δ / 2 := le_trans hs.2 (min_le_right _ _)
            linarith
          have hdiff : ‖ψ s - ψ c‖ ≤ ε * (s - c) := by
            have := hδ hs_dist
            simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hcs)] using this
          calc ‖ψ s - ψ 0‖
              = ‖(ψ s - ψ c) + (ψ c - ψ 0)‖ := by abel_nf
            _ ≤ ‖ψ s - ψ c‖ + ‖ψ c - ψ 0‖ := norm_add_le _ _
            _ ≤ ε * (s - c) + ε * c := add_le_add hdiff (hc_mem c ⟨hc0, le_refl c⟩)
            _ = ε * s := by ring
      have := le_csSup hS_bdd hc'S
      linarith
    rw [← hct_eq]
    exact hc_mem c ⟨hc0, le_refl c⟩
  have hnorm0 : ‖ψ t - ψ 0‖ = 0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp at hpos
    · have h1 := hle_eps (‖ψ t - ψ 0‖ / (2 * t)) (by positivity)
      have h2 : ‖ψ t - ψ 0‖ / (2 * t) * t = ‖ψ t - ψ 0‖ / 2 := by
        field_simp [ne_of_gt ht_pos]
      linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma is_const_of_hasDerivAt_zero {ψ : ℝ → ℂ}
    (hψ : ∀ s, HasDerivAt ψ 0 s) (t : ℝ) : ψ t = ψ 0 := by
  by_cases ht : 0 ≤ t
  · exact is_const_of_hasDerivAt_zero_nonneg hψ ht
  · have hneg : ∀ s, HasDerivAt (fun r => ψ (-r)) 0 s := by
      intro s
      rw [hasDerivAt_iff_isLittleO]
      have h1 := hasDerivAt_iff_isLittleO.mp (hψ (-s))
      have hcomp := h1.comp_tendsto (continuous_neg.tendsto s)
      rw [Asymptotics.isLittleO_iff] at hcomp ⊢
      intro c hc
      filter_upwards [hcomp hc] with r hr
      simp only [Function.comp_apply, smul_zero, sub_zero, Real.norm_eq_abs] at hr ⊢
      rwa [show |-r - -s| = |r - s| by rw [← abs_neg]; congr 1; ring] at hr
    have := is_const_of_hasDerivAt_zero_nonneg hneg (show 0 ≤ -t by linarith)
    simpa using this

private lemma core_U_mem {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {x : H} (hx : x ∈ core U e) (g : G) : U g x ∈ core U e := by
  rcases hx with ⟨S, hxS, hSU, hSD⟩
  exact ⟨S, hSU x hxS g, hSU, hSD⟩

private lemma core_diff_and_gen {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {x : H} (hx : x ∈ core U e) (i : I) :
    DifferentiableAt ℝ (orbit U e i x) 0 ∧ gen U e i x ∈ core U e := by
  rcases hx with ⟨S, hxS, hSU, hSD⟩
  exact ⟨(hSD x hxS i).1, ⟨S, (hSD x hxS i).2, hSU, hSD⟩⟩

private lemma hasDerivAt_orbit {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    (he_add : ∀ i s t, e i (s + t) = e i s * e i t)
    {x : H} (hx : x ∈ core U e) (i : I) (t : ℝ) :
    HasDerivAt (orbit U e i x) (gen U e i (U (e i t) x)) t := by
  have h0 : HasDerivAt (orbit U e i (U (e i t) x)) (gen U e i (U (e i t) x)) 0 :=
    (core_diff_and_gen U e (core_U_mem U e hx (e i t)) i).1.hasDerivAt
  have hcomp : HasDerivAt (fun s => orbit U e i (U (e i t) x) (s - t))
      (gen U e i (U (e i t) x)) t := by
    rw [hasDerivAt_iff_isLittleO] at h0 ⊢
    have htend : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
      have hcont : Continuous (fun s : ℝ => s - t) := continuous_id.sub continuous_const
      simpa [sub_self] using hcont.tendsto t
    have hc := h0.comp_tendsto htend
    simpa [Function.comp_def, sub_self, sub_zero] using hc
  have heq : (fun s => orbit U e i (U (e i t) x) (s - t)) = orbit U e i x := by
    funext s
    simp only [orbit, ← U_mul_apply, ← he_add, sub_add_cancel]
  rwa [heq] at hcomp

private lemma inner_gen_skew {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    (he0 : ∀ i, e i 0 = 1)
    {u v : H} (hu : u ∈ core U e) (hv : v ∈ core U e) (i : I) :
    ⟪gen U e i u, v⟫_ℂ + ⟪u, gen U e i v⟫_ℂ = 0 := by
  have hdu : HasDerivAt (orbit U e i u) (gen U e i u) 0 :=
    (core_diff_and_gen U e hu i).1.hasDerivAt
  have hdv : HasDerivAt (orbit U e i v) (gen U e i v) 0 :=
    (core_diff_and_gen U e hv i).1.hasDerivAt
  have hinner := hasDerivAt_inner_complex hdu hdv
  have hconst : (fun s : ℝ => ⟪orbit U e i u s, orbit U e i v s⟫_ℂ) = fun _ => ⟪u, v⟫_ℂ := by
    funext s
    exact (U (e i s)).inner_map_map u v
  rw [hconst] at hinner
  have h0 : HasDerivAt (fun _ : ℝ => ⟪u, v⟫_ℂ) 0 0 := hasDerivAt_const 0 _
  have heq := hinner.unique h0
  simp only [orbit, he0, map_one, U_one_apply] at heq
  exact heq

private lemma adjGraph_closure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Set (H × H)) : adjGraph (closure S) = adjGraph S := by
  ext z
  simp only [adjGraph, mem_ofPred_eq]
  constructor
  · intro hz x y hxy
    exact hz x y (subset_closure hxy)
  · intro hz x y hxy
    let f : H × H → ℂ := fun p => ⟪p.1, z.2⟫_ℂ - ⟪p.2, z.1⟫_ℂ
    have hf : Continuous f :=
      (continuous_fst.inner continuous_const).sub (continuous_snd.inner continuous_const)
    have hclosed : IsClosed {p : H × H | f p = 0} := isClosed_eq hf continuous_const
    have hsub : S ⊆ {p : H × H | f p = 0} := fun p hp => by
      simp only [mem_ofPred_eq, f, sub_eq_zero]
      exact hz p.1 p.2 hp
    have hmem : (x, y) ∈ {p : H × H | f p = 0} := closure_minimal hsub hclosed hxy
    exact sub_eq_zero.mp hmem

/-! ## Direction 1: groupComm U ⊆ derivedComm T -/

private lemma groupComm_preserves_core {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {A : H →L[ℂ] H} (hA : A ∈ groupComm U) {x : H} (hx : x ∈ core U e) :
    A x ∈ core U e := by
  rcases hx with ⟨S, hxS, hSU, hSD⟩
  refine ⟨A '' S, ⟨x, hxS, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hyS, rfl⟩ g
    exact ⟨U g y, hSU y hyS g, hA g y⟩
  · rintro _ ⟨y, hyS, rfl⟩ i
    have hdy : HasDerivAt (orbit U e i y) (gen U e i y) 0 := (hSD y hyS i).1.hasDerivAt
    have hA_orb : orbit U e i (A y) = fun t => A (orbit U e i y t) := by
      funext t
      exact (hA (e i t) y).symm
    have hdAy : HasDerivAt (orbit U e i (A y)) (A (gen U e i y)) 0 := by
      rw [hA_orb]
      exact hasDerivAt_clm_comp A hdy
    exact ⟨hdAy.differentiableAt, ⟨gen U e i y, (hSD y hyS i).2, hdAy.deriv.symm⟩⟩

private lemma groupComm_gen {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {A : H →L[ℂ] H} (hA : A ∈ groupComm U) {x : H} (hx : x ∈ core U e) (i : I) :
    gen U e i (A x) = A (gen U e i x) := by
  have hdx : HasDerivAt (orbit U e i x) (gen U e i x) 0 := (core_diff_and_gen U e hx i).1.hasDerivAt
  have hA_orb : orbit U e i (A x) = fun t => A (orbit U e i x t) := by
    funext t
    exact (hA (e i t) x).symm
  have hdAx : HasDerivAt (orbit U e i (A x)) (A (gen U e i x)) 0 := by
    rw [hA_orb]
    exact hasDerivAt_clm_comp A hdx
  exact hdAx.deriv

private lemma groupComm_word {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {A : H →L[ℂ] H} (hA : A ∈ groupComm U) :
    ∀ (l : List I) {x : H}, x ∈ core U e → word U e l (A x) = A (word U e l x)
  | [], _, _ => rfl
  | i :: l, x, hx => by
    simp only [word]
    rw [groupComm_gen U e hA hx i]
    exact groupComm_word U e hA l (core_diff_and_gen U e hx i).2

private lemma groupComm_eval {H G I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    {A : H →L[ℂ] H} (hA : A ∈ groupComm U) :
    ∀ (p : Expr I) {x : H}, x ∈ core U e → eval U e p (A x) = A (eval U e p x)
  | [], _, _ => (map_zero A).symm
  | (c, l) :: p, x, hx => by
    simp only [eval, map_add, map_smul]
    rw [groupComm_word U e hA l hx, groupComm_eval U e hA p hx]

private lemma groupComm_adjoint {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group G] (U : G →* (H ≃ₗᵢ[ℂ] H))
    {A : H →L[ℂ] H} (hA : A ∈ groupComm U) :
    ContinuousLinearMap.adjoint A ∈ groupComm U := by
  intro g x
  apply ext_inner_left ℂ
  intro y
  calc ⟪y, ContinuousLinearMap.adjoint A (U g x)⟫_ℂ
      = ⟪A y, U g x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A y (U g x)
    _ = ⟪U g⁻¹ (A y), x⟫_ℂ := by
        rw [← (U g).inner_map_map (U g⁻¹ (A y)) x, ← U_mul_apply,
            mul_inv_cancel, map_one, U_one_apply]
    _ = ⟪A (U g⁻¹ y), x⟫_ℂ := by rw [hA g⁻¹ y]
    _ = ⟪U g⁻¹ y, ContinuousLinearMap.adjoint A x⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right A (U g⁻¹ y) x).symm
    _ = ⟪y, U g (ContinuousLinearMap.adjoint A x)⟫_ℂ := by
        rw [← (U g).inner_map_map (U g⁻¹ y) _, ← U_mul_apply,
            mul_inv_cancel, map_one, U_one_apply]

private lemma groupComm_subset_derivedComm {H G I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Group G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    (T : Expr I → Set (H × H))
    (hT : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p)) :
    groupComm U ⊆ derivedComm T := by
  intro A hA p
  have hpres : ∀ (B : H →L[ℂ] H), B ∈ groupComm U → preserves B (T p) := by
    intro B hB
    have hgraph : preserves B (graph U e p) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy ⊢
      rw [← hy]
      exact ⟨groupComm_preserves_core U e hB hx, groupComm_eval U e hB p hx⟩
    rcases hT p with hp | hp
    · rw [hp]; exact hgraph
    · rw [hp]
      intro z hz
      have hcont : Continuous (fun w : H × H => (B w.1, B w.2)) :=
        (B.continuous.comp continuous_fst).prodMk (B.continuous.comp continuous_snd)
      exact closure_mono (image_subset_iff.mpr hgraph)
        (image_closure_subset_closure_image hcont ⟨z, hz, rfl⟩)
  refine ⟨hpres A hA, ?_⟩
  have hAdj : preserves (ContinuousLinearMap.adjoint A) (T p) :=
    hpres (ContinuousLinearMap.adjoint A) (groupComm_adjoint U hA)
  rintro ⟨z1, z2⟩ hz x y hxy
  have hxy' : (ContinuousLinearMap.adjoint A x, ContinuousLinearMap.adjoint A y) ∈ T p :=
    hAdj hxy
  calc ⟪x, A z2⟫_ℂ
      = ⟪ContinuousLinearMap.adjoint A x, z2⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_left A z2 x).symm
    _ = ⟪ContinuousLinearMap.adjoint A y, z1⟫_ℂ := hz _ _ hxy'
    _ = ⟪y, A z1⟫_ℂ := ContinuousLinearMap.adjoint_inner_left A z1 y

/-! ## Direction 2: derivedComm T ⊆ groupComm U -/

private lemma derivedComm_subset_groupComm {H G I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Group G]
    (U : G →* (H ≃ₗᵢ[ℂ] H)) (e : I → ℝ → G)
    (he0 : ∀ i, e i 0 = 1) (he_add : ∀ i s t, e i (s + t) = e i s * e i t)
    (hgen : ∀ g, ∃ l : List (I × ℝ), (l.map (fun z => e z.1 z.2)).prod = g)
    (hdense : Dense (core U e))
    (T : Expr I → Set (H × H))
    (hT : ∀ p, T p = graph U e p ∨ T p = closure (graph U e p)) :
    derivedComm T ⊆ groupComm U := by
  intro A hA
  have h_one_param : ∀ (i : I) (t : ℝ) (x : H), A (U (e i t) x) = U (e i t) (A x) := by
    intro i t
    have h_on_core : ∀ x ∈ core U e, A (U (e i t) x) = U (e i t) (A x) := by
      intro x hx
      let p : Expr I := [(1, [i])]
      have heval_p : ∀ y, eval U e p y = gen U e i y := fun y => by
        simp [p, eval, word]
      have hTp_sub : graph U e p ⊆ T p := by
        rcases hT p with hp | hp
        · rw [hp]
        · rw [hp]; exact subset_closure
      have hadj_eq : adjGraph (T p) = adjGraph (graph U e p) := by
        rcases hT p with hp | hp
        · rw [hp]
        · rw [hp]; exact adjGraph_closure _
      have hbilin : ∀ u ∈ core U e, ∀ v ∈ core U e,
          ⟪gen U e i u, A v⟫_ℂ + ⟪u, A (gen U e i v)⟫_ℂ = 0 := by
        intro u hu v hv
        have hu_adj : (u, -gen U e i u) ∈ adjGraph (T p) := by
          rw [hadj_eq]
          intro x' y' ⟨hx', hy'⟩
          dsimp only at hx' hy' ⊢
          rw [← hy', heval_p]
          have hsk := inner_gen_skew U e he0 hx' hu i
          rw [inner_neg_right]
          have : ⟪x', gen U e i u⟫_ℂ = -⟪gen U e i x', u⟫_ℂ := eq_neg_of_add_eq_zero_right hsk
          rw [this, neg_neg]
        have hv_mem : (v, gen U e i v) ∈ T p := hTp_sub ⟨hv, heval_p v⟩
        have hv_T : (A v, A (gen U e i v)) ∈ T p := (hA p).1 hv_mem
        have hrel := hu_adj (A v) (A (gen U e i v)) hv_T
        dsimp only at hrel
        rw [inner_neg_right] at hrel
        have hconj := congrArg (starRingEnd ℂ) hrel
        simp only [map_neg, inner_conj_symm] at hconj
        rw [← hconj, add_neg_cancel]
      have hinner_eq : ∀ z ∈ core U e, ⟪z, U (e i (-t)) (A (U (e i t) x))⟫_ℂ = ⟪z, A x⟫_ℂ := by
        intro z hz
        let ψ : ℝ → ℂ := fun s => ⟪orbit U e i z s, A (orbit U e i x s)⟫_ℂ
        have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
          intro s
          have hdz : HasDerivAt (orbit U e i z) (gen U e i (U (e i s) z)) s :=
            hasDerivAt_orbit U e he_add hz i s
          have hdx : HasDerivAt (orbit U e i x) (gen U e i (U (e i s) x)) s :=
            hasDerivAt_orbit U e he_add hx i s
          have hdAx : HasDerivAt (fun r => A (orbit U e i x r)) (A (gen U e i (U (e i s) x))) s :=
            hasDerivAt_clm_comp A hdx
          have h1 := hasDerivAt_inner_complex hdz hdAx
          have h0 : ⟪gen U e i (U (e i s) z), A (orbit U e i x s)⟫_ℂ +
              ⟪orbit U e i z s, A (gen U e i (U (e i s) x))⟫_ℂ = 0 :=
            hbilin _ (core_U_mem U e hz (e i s)) _ (core_U_mem U e hx (e i s))
          rwa [h0] at h1
        have hψ_const : ψ t = ψ 0 := is_const_of_hasDerivAt_zero hψ_deriv t
        have hψ0 : ψ 0 = ⟪z, A x⟫_ℂ := by
          simp [ψ, orbit, he0, U_one_apply]
        have hψt : ψ t = ⟪z, U (e i (-t)) (A (U (e i t) x))⟫_ℂ := by
          simp only [ψ, orbit]
          rw [← (U (e i (-t))).inner_map_map (U (e i t) z) (A (U (e i t) x)),
              ← U_mul_apply, ← he_add, neg_add_cancel, he0,
              map_one, U_one_apply]
        rw [← hψt, hψ_const, hψ0]
      have hdiff_zero : U (e i (-t)) (A (U (e i t) x)) = A x := by
        apply ext_inner_left ℂ
        intro y
        have hcont : Continuous (fun w : H => ⟪w, U (e i (-t)) (A (U (e i t) x))⟫_ℂ - ⟪w, A x⟫_ℂ) :=
          (continuous_id.inner continuous_const).sub (continuous_id.inner continuous_const)
        have hclosed : IsClosed {w : H | ⟪w, U (e i (-t)) (A (U (e i t) x))⟫_ℂ - ⟪w, A x⟫_ℂ = 0} :=
          isClosed_eq hcont continuous_const
        have hsub : core U e ⊆ {w : H | ⟪w, U (e i (-t)) (A (U (e i t) x))⟫_ℂ - ⟪w, A x⟫_ℂ = 0} :=
          fun w hw => sub_eq_zero.mpr (hinner_eq w hw)
        have hmem : y ∈ {w : H | ⟪w, U (e i (-t)) (A (U (e i t) x))⟫_ℂ - ⟪w, A x⟫_ℂ = 0} := by
          have := closure_minimal hsub hclosed
          rw [hdense.closure_eq] at this
          exact this (mem_univ y)
        exact sub_eq_zero.mp hmem
      calc A (U (e i t) x)
          = U (e i t) (U (e i (-t)) (A (U (e i t) x))) := by
              rw [← U_mul_apply, ← he_add, add_neg_cancel, he0,
                  map_one, U_one_apply]
        _ = U (e i t) (A x) := by rw [hdiff_zero]
    have hcont : Continuous (fun x : H => A (U (e i t) x) - U (e i t) (A x)) :=
      (A.continuous.comp (U (e i t)).continuous).sub ((U (e i t)).continuous.comp A.continuous)
    have hclosed : IsClosed {x : H | A (U (e i t) x) - U (e i t) (A x) = 0} :=
      isClosed_eq hcont continuous_const
    have hsub : core U e ⊆ {x : H | A (U (e i t) x) - U (e i t) (A x) = 0} :=
      fun x hx => sub_eq_zero.mpr (h_on_core x hx)
    intro x
    have hmem : x ∈ {x : H | A (U (e i t) x) - U (e i t) (A x) = 0} := by
      have := closure_minimal hsub hclosed
      rw [hdense.closure_eq] at this
      exact this (mem_univ x)
    exact sub_eq_zero.mp hmem
  intro g
  rcases hgen g with ⟨l, rfl⟩
  induction l with
  | nil =>
    intro x
    simp [U_one_apply]
  | cons p l ih =>
    intro x
    simp only [List.map_cons, List.prod_cons, U_mul_apply]
    rw [h_one_param p.1 p.2, ih]

end OMA.S_mo_475304

theorem OMA.solution : type_of% @OMA.S_mo_475304.main := by
  intro H G I _ _ _ _ U e he0 he_add hgen hdense T hT
  have heq : OMA.S_mo_475304.derivedComm T = OMA.S_mo_475304.groupComm U :=
    Set.Subset.antisymm
      (OMA.S_mo_475304.derivedComm_subset_groupComm U e he0 he_add hgen hdense T hT)
      (OMA.S_mo_475304.groupComm_subset_derivedComm U e T hT)
  exact ⟨heq, congrArg OMA.S_mo_475304.comm heq⟩
