import OMAStatements.S_mo_323306_c2
import Mathlib

namespace P323306
open Filter Topology OMA.S_mo_323306_c2

section similar
variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

/-- transport of functions -/
noncomputable def tr (ψ : Y → X) (c : ℝ) (w' : Y) (h : X → ℝ) : Y → ℝ :=
  fun y => c * (h (ψ y) - h (ψ w'))

lemma tr_cont (ψ : Y → X) (c : ℝ) (w' : Y) : Continuous (tr ψ c w') := by
  unfold tr; fun_prop

lemma tr_horo (φ : X ≃ Y) (c : ℝ) (h : ∀ a b, dist (φ a) (φ b) = c * dist a b)
    (w : X) (w' : Y) (y : X) :
    tr φ.symm c w' (horofunction w y) = horofunction w' (φ y) := by
  funext z
  have h1 := h (φ.symm z) y
  have h2 := h (φ.symm w') y
  simp only [Equiv.apply_symm_apply] at h1 h2
  simp only [tr, horofunction, h1, h2]; ring

lemma tr_maps (φ : X ≃ Y) (c : ℝ) (h : ∀ a b, dist (φ a) (φ b) = c * dist a b)
    (w : X) (w' : Y) :
    Set.MapsTo (tr φ.symm c w') (compactification w) (compactification w') := by
  refine Set.MapsTo.closure ?_ (tr_cont _ _ _)
  rintro _ ⟨y, rfl⟩
  exact ⟨φ y, (tr_horo φ c h w w' y).symm⟩

lemma vanish (w : X) {h : X → ℝ} (hh : h ∈ compactification w) : h w = 0 := by
  have hc : IsClosed {h : X → ℝ | h w = 0} := isClosed_eq (continuous_apply w) continuous_const
  refine closure_minimal ?_ hc hh
  rintro _ ⟨y, rfl⟩
  simp [horofunction]

lemma tr_inv (φ : X ≃ Y) (c : ℝ) (hc : 0 < c) (w : X) (w' : Y) {h : X → ℝ} (hw : h w = 0) :
    tr φ c⁻¹ w (tr φ.symm c w' h) = h := by
  funext x
  simp only [tr, Equiv.symm_apply_apply, hw]
  field_simp; ring

lemma similar (φ : X ≃ Y) (c : ℝ) (w : X) (w' : Y) (hc : 0 < c)
    (h : ∀ a b, dist (φ a) (φ b) = c * dist a b) : SameCompactification w w' := by
  have h' : ∀ a b, dist (φ.symm a) (φ.symm b) = c⁻¹ * dist a b := by
    intro a b
    have := h (φ.symm a) (φ.symm b)
    simp only [Equiv.apply_symm_apply] at this
    rw [this]; field_simp
  have m1 := tr_maps φ c h w w'
  have m2 := tr_maps φ.symm c⁻¹ h' w' w
  have i1 : ∀ g ∈ compactification w, tr φ c⁻¹ w (tr φ.symm c w' g) = g :=
    fun g hg => tr_inv φ c hc w w' (vanish w hg)
  have i2 : ∀ g ∈ compactification w', tr φ.symm c w' (tr φ c⁻¹ w g) = g := by
    intro g hg
    have := tr_inv φ.symm c⁻¹ (inv_pos.2 hc) w' w (vanish w' hg)
    simpa using this
  refine ⟨{ toFun := fun g => ⟨_, m1 g.2⟩
            invFun := fun g => ⟨tr φ c⁻¹ w g, by simpa using m2 g.2⟩
            left_inv := fun g => Subtype.ext (i1 g g.2)
            right_inv := fun g => Subtype.ext (i2 g g.2)
            continuous_toFun := ((tr_cont _ _ _).comp continuous_subtype_val).subtype_mk fun g => m1 g.2
            continuous_invFun := ((tr_cont _ _ _).comp continuous_subtype_val).subtype_mk
              fun g => by simpa using m2 g.2 }, ?_⟩
  intro g
  show (g : X → ℝ) ∈ boundary w ↔ tr φ.symm c w' g ∈ boundary w'
  have key : (g : X → ℝ) ∈ Set.range (horofunction w) ↔
      tr φ.symm c w' g ∈ Set.range (horofunction w') := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨φ y, by rw [← hy, tr_horo φ c h w w' y]⟩
    · rintro ⟨y, hy⟩
      refine ⟨φ.symm y, ?_⟩
      rw [← i1 g g.2, ← hy]
      have := tr_horo φ.symm c⁻¹ h' w' w y
      simpa using this.symm
  unfold boundary
  simp only [Set.mem_diff, key, g.2, m1 g.2]

end similar

section euclid
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma limit (w : E) {l : Filter E} (θ : E) (hθ : ‖θ‖ = 1)
    (h1 : Tendsto (fun y : E => ‖y‖) l atTop)
    (h2 : Tendsto (fun y : E => ‖y‖⁻¹ • y) l (𝓝 θ)) :
    Tendsto (horofunction w) l (𝓝 (linearHoro w θ)) := by
  rw [tendsto_pi_nhds]
  intro x
  have h0 : Tendsto (fun y : E => ‖y‖⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp h1
  have hn : ∀ a : E, Tendsto (fun y : E => ‖‖y‖⁻¹ • a - ‖y‖⁻¹ • y‖) l (𝓝 1) := by
    intro a
    have := ((h0.smul_const a).sub h2).norm
    simpa [hθ] using this
  have hin : Tendsto (fun y : E => inner ℝ (‖y‖⁻¹ • y) (x - w)) l (𝓝 (inner ℝ θ (x - w))) :=
    h2.inner tendsto_const_nhds
  have hnum : Tendsto (fun y : E => ‖y‖⁻¹ * (‖x‖ ^ 2 - ‖w‖ ^ 2)
      - 2 * inner ℝ (‖y‖⁻¹ • y) (x - w)) l
      (𝓝 (0 * (‖x‖ ^ 2 - ‖w‖ ^ 2) - 2 * inner ℝ θ (x - w))) :=
    (h0.mul_const _).sub (hin.const_mul 2)
  have hq := hnum.div ((hn x).add (hn w)) (by norm_num)
  have e : (0 * (‖x‖ ^ 2 - ‖w‖ ^ 2) - 2 * inner ℝ θ (x - w)) / (1 + 1) = linearHoro w θ x := by
    unfold linearHoro; ring
  rw [e] at hq
  refine hq.congr' ?_
  filter_upwards [h1.eventually_gt_atTop (‖x‖ + ‖w‖)] with y hy
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hy
  have hp : 0 < ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    have := norm_nonneg w
    linarith
  have hs : ∀ a : E, ‖‖y‖⁻¹ • a - ‖y‖⁻¹ • y‖ = ‖y‖⁻¹ * ‖a - y‖ := by
    intro a; rw [← smul_sub, norm_smul]; simp
  simp only [Pi.div_apply]
  rw [hs, hs, inner_smul_left, ← mul_add]
  have hd : 0 < ‖x - y‖ + ‖w - y‖ := by positivity
  have ex := norm_sub_sq_real x y
  have ew := norm_sub_sq_real w y
  have ei : (inner ℝ y (x - w) : ℝ) = inner ℝ x y - inner ℝ w y := by
    rw [inner_sub_right, real_inner_comm, real_inner_comm w y]
  unfold horofunction
  rw [dist_eq_norm, dist_eq_norm, div_eq_iff (by positivity), ei]
  simp only [map_inv₀, conj_trivial]
  linear_combination (-‖y‖⁻¹) * ex + ‖y‖⁻¹ * ew

lemma horo_cont (w : E) : Continuous (horofunction w) := by
  unfold horofunction; fun_prop

lemma not_range (w θ : E) (hθ : ‖θ‖ = 1) : linearHoro w θ ∉ Set.range (horofunction w) := by
  rintro ⟨y, hy⟩
  have := congrFun hy (w + (dist w y + 1) • θ)
  simp only [horofunction, linearHoro, add_sub_cancel_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hθ] at this
  have h2 := dist_nonneg (x := w + (dist w y + 1) • θ) (y := y)
  linarith

lemma lin_inj (w : E) : Function.Injective (linearHoro w) := by
  intro a b h
  refine ext_inner_right ℝ fun v => ?_
  have := congrFun h (w + v)
  simpa [linearHoro] using this

lemma dich [FiniteDimensional ℝ E] (w : E) (V : Ultrafilter E) (h : E → ℝ)
    (hV : Tendsto (horofunction w) V (𝓝 h)) :
    h ∈ Set.range (horofunction w) ∨
    (Tendsto (fun y : E => ‖y‖) V atTop ∧ ∃ θ : E, ‖θ‖ = 1 ∧
      Tendsto (fun y : E => ‖y‖⁻¹ • y) V (𝓝 θ) ∧ h = linearHoro w θ) := by
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  by_cases hb : ∃ R : ℝ, Metric.closedBall (0 : E) R ∈ V
  · left
    obtain ⟨R, hR⟩ := hb
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds V
      (le_principal_iff.2 hR)
    exact ⟨y, tendsto_nhds_unique (((horo_cont w).tendsto y).mono_left hy) hV⟩
  · right
    push_neg at hb
    have h1 : Tendsto (fun y : E => ‖y‖) V atTop := by
      rw [tendsto_atTop]
      intro R
      have := Ultrafilter.compl_mem_iff_notMem.2 (hb R)
      filter_upwards [this] with y hy
      simp at hy; exact hy.le
    have hne : ∀ᶠ y : E in V, ‖‖y‖⁻¹ • y‖ = 1 := by
      filter_upwards [h1.eventually_gt_atTop 0] with y hy
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']
    obtain ⟨θ, hθ, hl⟩ := (isCompact_sphere (0 : E) 1).ultrafilter_le_nhds
      (V.map (fun y : E => ‖y‖⁻¹ • y)) (le_principal_iff.2 (by
        show ∀ᶠ y : E in V, _ ∈ _
        filter_upwards [hne] with y hy
        simpa using hy))
    have hθ' : ‖θ‖ = 1 := by simpa using hθ
    exact ⟨h1, θ, hθ', hl, tendsto_nhds_unique hV (limit w θ hθ' h1 hl)⟩

lemma bdry [FiniteDimensional ℝ E] (w : E) :
    boundary w = linearHoro w '' Metric.sphere (0 : E) 1 := by
  ext h
  constructor
  · rintro ⟨h1, h2⟩
    have hne : (comap (horofunction w) (𝓝 h)).NeBot := by
      rw [comap_neBot_iff]
      intro t ht
      obtain ⟨_, hz, y, rfl⟩ := mem_closure_iff_nhds.1 h1 t ht
      exact ⟨y, hz⟩
    have hV : Tendsto (horofunction w) (Ultrafilter.of (comap (horofunction w) (𝓝 h))) (𝓝 h) :=
      tendsto_comap.mono_left (Ultrafilter.of_le _)
    rcases dich w _ h hV with h3 | ⟨-, θ, hθ, -, rfl⟩
    · exact absurd h3 h2
    · exact ⟨θ, by simpa using hθ, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    have hθ' : ‖θ‖ = 1 := by simpa using hθ
    refine ⟨?_, not_range w θ hθ'⟩
    have hnn : ∀ n : ℕ, ‖(n : ℝ) • θ‖ = n := fun n => by rw [norm_smul, hθ']; simp
    have := limit w (l := map (fun n : ℕ => (n : ℝ) • θ) atTop) θ hθ'
      (by
        rw [tendsto_map'_iff]
        simpa only [Function.comp_def, hnn] using tendsto_natCast_atTop_atTop (R := ℝ))
      (by
        rw [tendsto_map'_iff]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (n : ℝ) ≠ 0 := by positivity
        simp only [Function.comp_def, hnn]
        rw [smul_smul, inv_mul_cancel₀ this, one_smul])
    exact mem_closure_of_tendsto this (Eventually.of_forall fun y => ⟨y, rfl⟩)

lemma lin_cont (w : E) : Continuous (linearHoro w) := by
  unfold linearHoro; fun_prop

end euclid
end P323306

open P323306 OMA.S_mo_323306_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_323306_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ w
    haveI : ProperSpace E := FiniteDimensional.proper ℝ E
    refine ⟨bdry w, ?_, ?_⟩
    · have hc : Continuous (fun θ : Metric.sphere (0 : E) 1 => linearHoro w (θ : E)) :=
        (lin_cont w).comp continuous_subtype_val
      have hi : Function.Injective (fun θ : Metric.sphere (0 : E) 1 => linearHoro w (θ : E)) :=
        fun a b h => Subtype.ext (lin_inj w h)
      have e := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
      have hr : Set.range (fun θ : Metric.sphere (0 : E) 1 => linearHoro w (θ : E)) = boundary w := by
        rw [bdry w, Set.image_eq_range]
      exact ⟨(e.trans (Homeomorph.setCongr hr)).symm⟩
    · intro u θ hθ
      have hθ' : ‖θ‖ = 1 := by simpa using hθ
      constructor
      · intro h
        have key : ∀ g : Ultrafilter ℕ, (g : Filter ℕ) ≤ atTop →
            Tendsto (fun n => ‖u n‖) g atTop ∧ Tendsto (fun n => ‖u n‖⁻¹ • u n) g (𝓝 θ) := by
          intro g hg
          have hV : Tendsto (horofunction w) (g.map u) (𝓝 (linearHoro w θ)) := by
            rw [Ultrafilter.coe_map, tendsto_map'_iff]
            exact h.mono_left hg
          rcases dich w _ _ hV with h3 | ⟨h1, θ', -, h2, h4⟩
          · exact absurd h3 (not_range w θ hθ')
          · rw [lin_inj w h4]
            rw [Ultrafilter.coe_map, tendsto_map'_iff] at h1 h2
            exact ⟨h1, h2⟩
        exact ⟨(tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).1,
          (tendsto_iff_ultrafilter _ _ _).2 fun g hg => (key g hg).2⟩
      · rintro ⟨h1, h2⟩
        have := limit w (l := map u atTop) θ hθ' (tendsto_map'_iff.2 h1) (tendsto_map'_iff.2 h2)
        exact tendsto_map'_iff.1 this
  · intro E F _ _ _ _ _ _ w w' h
    let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr h)
    exact similar e.toEquiv 1 w w' one_pos fun a b => by
      rw [one_mul]; exact e.dist_map a b
  · intro X Y _ _ φ c w w' hc h
    exact similar φ c w w' hc h
