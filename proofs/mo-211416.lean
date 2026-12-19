import OMAStatements.S_mo_211416
import Mathlib

namespace OMA.W3007

open Set Filter Module
open scoped Topology InnerProductSpace ContDiff

/-- Extending a subspace by one dimension. -/
theorem step_up {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (h : finrank ℝ W < finrank ℝ E) :
    ∃ W' : Submodule ℝ E, W ≤ W' ∧ finrank ℝ W' = finrank ℝ W + 1 := by
  have hne : W ≠ ⊤ := by
    intro hW
    rw [hW, finrank_top] at h
    exact lt_irrefl _ h
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra hc
    push Not at hc
    exact hne (eq_top_iff.2 fun x _ => hc x)
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ W.zero_mem)
  refine ⟨W ⊔ (ℝ ∙ v), le_sup_left, ?_⟩
  have hinf : W ⊓ (ℝ ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxW, hxv⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxv
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      apply hv
      have := W.smul_mem c⁻¹ hxW
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at this
  exact this

theorem extend_to {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∀ (d : ℕ) (W : Submodule ℝ E), finrank ℝ W + d ≤ finrank ℝ E →
      ∃ W' : Submodule ℝ E, W ≤ W' ∧ finrank ℝ W' = finrank ℝ W + d := by
  intro d
  induction d with
  | zero => intro W _; exact ⟨W, le_rfl, rfl⟩
  | succ d ih =>
    intro W hW
    obtain ⟨W1, h1, h1r⟩ := step_up W (by omega)
    obtain ⟨W2, h2, h2r⟩ := ih W1 (by omega)
    exact ⟨W2, h1.trans h2, by omega⟩

theorem exists_three {n : ℕ} (hn : 3 ≤ n) (e x : OMA.S_mo_211416.Space n) :
    ∃ H : Submodule ℝ (OMA.S_mo_211416.Space n), finrank ℝ H = 3 ∧ e ∈ H ∧ x ∈ H := by
  let W := Submodule.span ℝ (Set.range ![e, x])
  have hW : finrank ℝ W ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![e, x]
    rw [Fintype.card_fin] at this
    exact this
  have hE : finrank ℝ (OMA.S_mo_211416.Space n) = n := finrank_euclideanSpace_fin
  obtain ⟨H, hWH, hH⟩ := extend_to (3 - finrank ℝ W) W (by omega)
  refine ⟨H, by omega, hWH (Submodule.subset_span ⟨0, rfl⟩),
    hWH (Submodule.subset_span ⟨1, rfl⟩)⟩

/-- The geometric core: a supporting plane through the axis. -/
theorem extremal {n : ℕ} (e : OMA.S_mo_211416.Space n)
    (q : OMA.S_mo_211416.Space n → ℂ) (hq : HasCompactSupport q)
    (a : OMA.S_mo_211416.Space n) (ha : inner ℝ a e = 0)
    (hsep : ∀ x ∈ tsupport q, inner ℝ a x < 0)
    (H : Submodule ℝ (OMA.S_mo_211416.Space n)) (hH : finrank ℝ H = 3) (heH : e ∈ H)
    (hK : (tsupport (OMA.S_mo_211416.Slice q H)).Nonempty) :
    ∃ x ∈ tsupport (OMA.S_mo_211416.Slice q H), ∃ u : H, ‖u‖ = 1 ∧
      inner ℝ u (⟨e, heH⟩ : H) = 0 ∧ inner ℝ u x = 0 ∧
      ∀ y ∈ tsupport (OMA.S_mo_211416.Slice q H), inner ℝ u y ≤ 0 := by
  set K := tsupport (OMA.S_mo_211416.Slice q H) with hKdef
  set e' : H := ⟨e, heH⟩
  have hclosed : IsClosed (H : Set (OMA.S_mo_211416.Space n)) :=
    H.closed_of_finiteDimensional
  have hemb : Topology.IsClosedEmbedding ((↑) : H → OMA.S_mo_211416.Space n) :=
    hclosed.isClosedEmbedding_subtypeVal
  have hKc : IsCompact K := (hq.comp_isClosedEmbedding hemb).isCompact
  have hKsub : K ⊆ ((↑) : H → OMA.S_mo_211416.Space n) ⁻¹' tsupport q :=
    tsupport_comp_subset_preimage q continuous_subtype_val
  -- representing the separating functional inside H
  let Lf : StrongDual ℝ H := (innerSL ℝ a).comp H.subtypeL
  let r : H := (InnerProductSpace.toDual ℝ H).symm Lf
  have hr : ∀ y : H, inner ℝ r y = inner ℝ a (y : OMA.S_mo_211416.Space n) := by
    intro y
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  set f1 : H := -r
  have hf1 : ∀ y ∈ K, 0 < inner ℝ f1 y := by
    intro y hy
    simp only [f1, inner_neg_left, hr]
    have := hsep _ (hKsub hy)
    linarith
  have hf1e : inner ℝ f1 e' = 0 := by
    simp only [f1, inner_neg_left, hr]
    simp [e', ha]
  -- a second direction orthogonal to e and f1
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range ![e', f1])
  have hW : finrank ℝ W ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![e', f1]
    rw [Fintype.card_fin] at this
    exact this
  have hWW := W.finrank_add_finrank_orthogonal
  rw [hH] at hWW
  have hWo : Wᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hWW
    omega
  obtain ⟨f2, hf2W, hf2ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWo
  have hf2e : inner ℝ e' f2 = 0 :=
    (Submodule.mem_orthogonal W f2).1 hf2W e' (Submodule.subset_span ⟨0, rfl⟩)
  have hf2f1 : inner ℝ f1 f2 = 0 :=
    (Submodule.mem_orthogonal W f2).1 hf2W f1 (Submodule.subset_span ⟨1, rfl⟩)
  have hs : ∀ (c : ℝ) (v w : H), inner ℝ (c • v) w = c * inner ℝ v w :=
    fun c v w => real_inner_smul_left v w c
  -- maximize the slope
  have hcont : ContinuousOn (fun y : H => inner ℝ f2 y / inner ℝ f1 y) K := by
    apply ContinuousOn.div
    · exact (continuous_const.inner continuous_id).continuousOn
    · exact (continuous_const.inner continuous_id).continuousOn
    · intro y hy; exact (hf1 y hy).ne'
  obtain ⟨x, hxK, hxmax⟩ := hKc.exists_isMaxOn hK hcont
  set M := inner ℝ f2 x / inner ℝ f1 x
  set u0 : H := f2 - M • f1
  have hu0y : ∀ y ∈ K, inner ℝ u0 y ≤ 0 := by
    intro y hy
    have h1 := hf1 y hy
    have h2 : inner ℝ f2 y / inner ℝ f1 y ≤ M := hxmax hy
    rw [div_le_iff₀ h1] at h2
    rw [inner_sub_left, hs]
    linarith
  have hu0x : inner ℝ u0 x = 0 := by
    have h1 := hf1 x hxK
    rw [inner_sub_left, hs]
    simp only [M]
    field_simp
    ring
  have hu0e : inner ℝ u0 e' = 0 := by
    rw [inner_sub_left, hs, hf1e, real_inner_comm, hf2e]
    ring
  have hu0ne : u0 ≠ 0 := by
    intro h0
    have : inner ℝ u0 f2 = ‖f2‖ ^ 2 := by
      rw [inner_sub_left, hs, hf2f1, real_inner_self_eq_norm_sq]
      ring
    rw [h0, inner_zero_left] at this
    have := norm_pos_iff.2 hf2ne
    nlinarith
  have hn : 0 < ‖u0‖ := norm_pos_iff.2 hu0ne
  refine ⟨x, hxK, ‖u0‖⁻¹ • u0, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [hs, hu0e, mul_zero]
  · rw [hs, hu0x, mul_zero]
  · intro y hy
    rw [hs]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hn.le) (hu0y y hy)

theorem slice_ne {n : ℕ} (q : OMA.S_mo_211416.Space n → ℂ)
    (H : Submodule ℝ (OMA.S_mo_211416.Space n)) (x : OMA.S_mo_211416.Space n) (hx : x ∈ H)
    (hqx : q x ≠ 0) : (tsupport (OMA.S_mo_211416.Slice q H)).Nonempty :=
  ⟨⟨x, hx⟩, subset_tsupport _ hqx⟩

theorem radon_zero_of_vanish {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℂ) (v : E) (hv : ‖v‖ = 1) (s : ℝ)
    (hvan : ∀ z : E, inner ℝ v z = s → f z = 0) : OMA.S_mo_211416.radon f v s = 0 := by
  unfold OMA.S_mo_211416.radon
  simp only
  have : ∀ y, f (s • v + ↑((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).repr.symm y)) = 0 := by
    intro y
    apply hvan
    set w := (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).repr.symm y
    have hw : inner ℝ v (w : E) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    rw [inner_add_right, hw, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  simp [this]

end OMA.W3007

open Set Filter Module in
open scoped Topology InnerProductSpace ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_211416.main := by
  intro n hn e he q _ hq a ha hsep δ hδ
  constructor
  · intro hyp
    by_contra hne
    obtain ⟨x0, hx0⟩ : ∃ x0, q x0 ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    obtain ⟨H, hH, heH, hx0H⟩ := OMA.W3007.exists_three hn e x0
    obtain ⟨x, hxK, u, hu1, hue, hux, huK⟩ := OMA.W3007.extremal e q hq a ha hsep H hH heH
      (OMA.W3007.slice_ne q H x0 hx0H hx0)
    have hfam : OMA.S_mo_211416.InFamily (⟨e, heH⟩ : H) δ u 0 := by
      refine ⟨hu1, ?_⟩
      rw [hue]; nlinarith
    apply hyp H hH heH u 0 hfam x hux 1
    refine ⟨hxK, by rw [one_smul]; intro h0; rw [h0, norm_zero] at hu1; norm_num at hu1, ?_⟩
    refine ⟨fun y => inner ℝ ((1 : ℝ) • u) y, ?_, ?_, ?_⟩
    · exact (innerSL ℝ ((1 : ℝ) • u)).contDiff
    · exact (innerSL ℝ ((1 : ℝ) • u)).hasFDerivAt
    · apply eventually_nhdsWithin_of_forall
      intro y hy
      simp only [one_smul]
      rw [hux]
      exact huK y hy
  · intro hrad hBQ
    by_contra hne
    obtain ⟨x0, hx0⟩ : ∃ x0, q x0 ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    obtain ⟨H, hH, heH, hx0H⟩ := OMA.W3007.exists_three hn e x0
    obtain ⟨x, hxK, u, hu1, hue, hux, huK⟩ := OMA.W3007.extremal e q hq a ha hsep H hH heH
      (OMA.W3007.slice_ne q H x0 hx0H hx0)
    set K := tsupport (OMA.S_mo_211416.Slice q H)
    have hclosed : IsClosed (H : Set (OMA.S_mo_211416.Space n)) :=
      H.closed_of_finiteDimensional
    have hKc : IsCompact K :=
      (hq.comp_isClosedEmbedding hclosed.isClosedEmbedding_subtypeVal).isCompact
    obtain ⟨R0, hR0⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
    set R := max R0 0
    have hR : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => (hR0 y hy).trans (le_max_left _ _)
    have hR0' : 0 ≤ R := le_max_right _ _
    set ε := δ / (2 * (R + 1))
    have hεpos : 0 < ε := by positivity
    have hεR : ε * R ≤ δ / 2 := by
      have : ε * R = δ / 2 * (R / (R + 1)) := by simp only [ε]; field_simp
      rw [this]
      have : R / (R + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have hεle : ε ≤ δ / 2 := by
      simp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set e' : H := ⟨e, heH⟩
    have he' : ‖e'‖ = 1 := by rw [← he]; rfl
    have hvan := hBQ H hH heH u (-(δ / 2)) hu1 ⟨ε, hεpos, ?_⟩
    · have hev : OMA.S_mo_211416.Slice q H =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen {z : H | -(δ / 2) < inner ℝ u z} :=
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
        have hxmem : x ∈ {z : H | -(δ / 2) < inner ℝ u z} := by
          simp only [Set.mem_ofPred_eq, hux]; linarith
        filter_upwards [hopen.mem_nhds hxmem] with z hz
        exact hvan z hz
      exact (notMem_tsupport_iff_eventuallyEq.2 hev) hxK
    · intro v s hv hvu hs
      by_cases hin : s ^ 2 + (inner ℝ v e') ^ 2 < δ ^ 2
      · exact hrad H hH heH v s ⟨hv, hin⟩
      · apply OMA.W3007.radon_zero_of_vanish _ v hv s
        have hve : |inner ℝ v e'| ≤ ε := by
          have : inner ℝ v e' = inner ℝ (v - u) e' := by rw [inner_sub_left, hue, sub_zero]
          rw [this]
          calc |inner ℝ (v - u) e'| ≤ ‖v - u‖ * ‖e'‖ := abs_real_inner_le_norm _ _
            _ ≤ ε := by rw [he', mul_one]; exact hvu.le
        have hsbig : ε * R < s := by
          by_contra hsmall
          push Not at hsmall
          apply hin
          have h1 : s ^ 2 ≤ (δ / 2) ^ 2 := by
            apply sq_le_sq' <;> nlinarith
          have h2 : (inner ℝ v e') ^ 2 ≤ (δ / 2) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hve.trans hεle) 2
          nlinarith
        intro z hz
        apply image_eq_zero_of_notMem_tsupport
        intro hzK
        have h1 : inner ℝ v z = inner ℝ u z + inner ℝ (v - u) z := by
          rw [inner_sub_left]; ring
        have h2 : inner ℝ (v - u) z ≤ ε * R := by
          calc inner ℝ (v - u) z ≤ ‖v - u‖ * ‖z‖ := real_inner_le_norm _ _
            _ ≤ ε * R := mul_le_mul hvu.le (hR z hzK) (norm_nonneg _) hεpos.le
        have h3 := huK z hzK
        linarith
