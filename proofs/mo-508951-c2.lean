import OMAStatements.S_mo_508951_c2
import Mathlib

open Filter Topology Set
open scoped Manifold ContDiff

namespace W4b508951

/-- `A` is finite and each of its points has small neighbourhoods which stay connected without `A`. -/
def Good (X : Type) [TopologicalSpace X] (A : Set X) : Prop :=
  A.Finite ∧ ∀ a ∈ A, ∀ U ∈ 𝓝 a, ∃ W ∈ 𝓝 a, W ⊆ U ∧ IsPreconnected (W \ A) ∧ (W \ A).Nonempty

theorem Good.dense {X : Type} [TopologicalSpace X] {A : Set X} (h : Good X A) : Dense Aᶜ := by
  intro a
  by_cases ha : a ∈ A
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨W, _, hWU, _, x, hx⟩ := h.2 a ha U hU
    exact ⟨x, hWU hx.1, hx.2⟩
  · exact subset_closure ha

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
  [T2Space X] [T2Space Y] {A : Set X} {B : Set Y}

theorem near (e : ↥Aᶜ ≃ₜ ↥Bᶜ) {a : X} (ha : a ∈ A) {O : Set Y} (hO : IsOpen O) (hB : B ⊆ O) :
    ∃ U ∈ 𝓝 a, ∀ t : ↥Aᶜ, (t : X) ∈ U → (e t : Y) ∈ O := by
  have hK : IsCompact ((↑) ⁻¹' Oᶜ : Set ↥Bᶜ) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr (compl_subset_compl.mpr hB)]
    exact hO.isClosed_compl.isCompact
  have hK' : IsClosed ((fun y : ↥Bᶜ => (e.symm y : X)) '' ((↑) ⁻¹' Oᶜ)) :=
    (hK.image (continuous_subtype_val.comp e.symm.continuous)).isClosed
  refine ⟨_, hK'.isOpen_compl.mem_nhds ?_, fun t ht => ?_⟩
  · rintro ⟨y, _, hy⟩
    exact (e.symm y).2 (by rw [show (e.symm y : X) = a from hy]; exact ha)
  · by_contra h
    exact ht ⟨e t, h, by simp⟩

theorem lim (hA : Good X A) (hB : Good Y B) (e : ↥Aᶜ ≃ₜ ↥Bᶜ) (x : X) :
    ∃ y, Tendsto (fun t : ↥Aᶜ => (e t : Y)) (comap (↑) (𝓝 x)) (𝓝 y) := by
  by_cases hx : x ∈ A
  swap
  · refine ⟨e ⟨x, hx⟩, ?_⟩
    have : comap ((↑) : ↥Aᶜ → X) (𝓝 x) = 𝓝 ⟨x, hx⟩ := (nhds_subtype_eq_comap).symm
    rw [this]
    exact (continuous_subtype_val.comp e.continuous).tendsto _
  obtain ⟨V, hV, hd⟩ := hB.1.t2_separation
  have hO : IsOpen (⋃ b ∈ B, V b) := isOpen_biUnion fun b _ => (hV b).2
  obtain ⟨U, hU, hU'⟩ := near e hx hO fun b hb => mem_biUnion hb (hV b).1
  obtain ⟨W, hW, hWU, hc, t₀, ht₀⟩ := hA.2 x hx U hU
  obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.mp (hU' ⟨t₀, ht₀.2⟩ (hWU ht₀.1))
  let R : Set Y := ⋃ b' ∈ B \ {b}, V b'
  have hR : IsOpen R := isOpen_biUnion fun b _ => (hV b).2
  have dis : Disjoint (V b) R := by
    rw [disjoint_iUnion₂_right]
    intro b' h'
    exact hd hb h'.1 (Ne.symm h'.2)
  have cov : (⋃ b ∈ B, V b) ⊆ V b ∪ R := by
    intro y hy
    obtain ⟨b', h1, h2⟩ := mem_iUnion₂.mp hy
    by_cases h : b' = b
    · exact Or.inl (h ▸ h2)
    · exact Or.inr (mem_biUnion (show b' ∈ B \ {b} from ⟨h1, h⟩) h2)
  have hin : ∀ t : ↥Aᶜ, (t : X) ∈ W → (e t : Y) ∈ V b := by
    have pc : IsPreconnected ((fun t : ↥Aᶜ => (e t : Y)) '' ((↑) ⁻¹' W)) := by
      refine IsPreconnected.image ?_ _ (continuous_subtype_val.comp e.continuous).continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe, inter_comm]
      exact hc
    have ne : ((fun t : ↥Aᶜ => (e t : Y)) '' ((↑) ⁻¹' W) ∩ V b).Nonempty :=
      ⟨e ⟨t₀, ht₀.2⟩, mem_image_of_mem (fun t : ↥Aᶜ => (e t : Y)) (show (⟨t₀, ht₀.2⟩ : ↥Aᶜ) ∈ ((↑) ⁻¹' W : Set ↥Aᶜ) from ht₀.1), hb'⟩
    have sub := pc.subset_left_of_subset_union (hV b).2 hR dis (by
      rintro _ ⟨t, ht, rfl⟩
      exact cov (hU' t (hWU ht))) ne
    exact fun t ht => sub ⟨t, ht, rfl⟩
  refine ⟨b, ?_⟩
  rw [(nhds_basis_opens b).tendsto_right_iff]
  rintro V' ⟨hbV', hV'⟩
  obtain ⟨U₂, hU₂, h₂⟩ := near e hx (hV'.union hR) (by
    intro b' h'
    by_cases h : b' = b
    · exact Or.inl (h ▸ hbV')
    · exact Or.inr (mem_biUnion (show b' ∈ B \ {b} from ⟨h', h⟩) (hV b').1))
  filter_upwards [preimage_mem_comap (inter_mem hW hU₂)] with t ht
  rcases h₂ t ht.2 with h | h
  · exact h
  · exact absurd h (disjoint_left.mp dis (hin t ht.1))

theorem di (hA : Good X A) : IsDenseInducing ((↑) : ↥Aᶜ → X) :=
  ⟨IsInducing.subtypeVal, hA.dense.denseRange_val⟩

theorem ext_exists (hA : Good X A) (hB : Good Y B) (e : ↥Aᶜ ≃ₜ ↥Bᶜ) :
    ∃ f : X → Y, Continuous f ∧ ∀ t : ↥Aᶜ, f t = e t :=
  ⟨(di hA).extend fun t => (e t : Y), (di hA).continuous_extend (lim hA hB e),
    fun t => (di hA).extend_eq (continuous_subtype_val.comp e.continuous) t⟩

theorem homeo (hA : Good X A) (hB : Good Y B) (e : ↥Aᶜ ≃ₜ ↥Bᶜ) :
    ∃ E : X ≃ₜ Y, ∀ t : ↥Aᶜ, E t = e t := by
  obtain ⟨f, hf, hf'⟩ := ext_exists hA hB e
  obtain ⟨g, hg, hg'⟩ := ext_exists hB hA e.symm
  have h1 : g ∘ f = id := (di hA).dense.equalizer (hg.comp hf) continuous_id (by
    funext t
    simp [hf', hg'])
  have h2 : f ∘ g = id := (di hB).dense.equalizer (hf.comp hg) continuous_id (by
    funext t
    simp [hf', hg'])
  exact ⟨⟨⟨f, g, congrFun h1, congrFun h2⟩, hf, hg⟩, hf'⟩

theorem uniq (hA : Good X A) (e : ↥Aᶜ ≃ₜ ↥Bᶜ) (E F : X ≃ₜ Y) (hE : ∀ t : ↥Aᶜ, E t = e t)
    (hF : ∀ t : ↥Aᶜ, F t = e t) : E = F := by
  have := (di hA).dense.equalizer E.continuous F.continuous (by
    funext t
    simp [hE, hF])
  exact Homeomorph.ext (congrFun this)

theorem carries (e : ↥Aᶜ ≃ₜ ↥Bᶜ) (E : X ≃ₜ Y) (hE : ∀ t : ↥Aᶜ, E t = e t) : E '' A = B := by
  have h : E '' Aᶜ = Bᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hE ⟨x, hx⟩]
      exact (e _).2
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, (e.symm _).2, by rw [hE]; simp⟩
  rw [image_compl_eq E.bijective] at h
  exact compl_injective h

end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X]

/-- The point of the half line with coordinate `max r 0`. -/
noncomputable def mk (r : ℝ) : EuclideanHalfSpace 1 := ⟨WithLp.toLp 2 fun _ => max r 0, le_max_right _ _⟩

theorem mk_cont : Continuous mk := by
  unfold mk
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id.max continuous_const)

theorem mk_coord {r : ℝ} (hr : 0 ≤ r) : (mk r).1 0 = r := max_eq_left hr

theorem mk_self (h : EuclideanHalfSpace 1) : mk (h.1 0) = h := by
  apply Subtype.ext
  ext i
  rw [Subsingleton.elim i 0]
  exact max_eq_left h.2

theorem bd_iff (p q : X) (hq : q ∈ (chartAt (EuclideanHalfSpace 1) p).source) :
    q ∈ (𝓡∂ 1).boundary X ↔ (chartAt (EuclideanHalfSpace 1) p q).1 0 = 0 := by
  have := ModelWithCorners.isBoundaryPoint_iff_of_mem_atlas (I := 𝓡∂ 1) (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 1) p) hq
  change (𝓡∂ 1).IsBoundaryPoint q ↔ _
  have fr (s : Set (EuclideanSpace ℝ (Fin 1))) {x} (hx : x ∈ s) : x ∈ frontier s ↔ x ∉ interior s := by
    rw [frontier, Set.mem_sdiff, and_iff_right (subset_closure hx)]
  have hx : (chartAt (EuclideanHalfSpace 1) p).extend (𝓡∂ 1) q ∈
      ((chartAt (EuclideanHalfSpace 1) p).extend (𝓡∂ 1)).target :=
    ((chartAt (EuclideanHalfSpace 1) p).extend (𝓡∂ 1)).map_source (by
      rw [OpenPartialHomeomorph.extend_source]; exact hq)
  have ho : IsOpen ((𝓡∂ 1).symm ⁻¹' (chartAt (EuclideanHalfSpace 1) p).target) :=
    (chartAt (EuclideanHalfSpace 1) p).open_target.preimage (𝓡∂ 1).continuous_symm
  rw [this, fr _ hx]
  rw [OpenPartialHomeomorph.extend_target] at hx ⊢
  rw [interior_inter, ho.interior_eq, mem_inter_iff, and_iff_right hx.1, ← fr _ hx.2,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

theorem good [CompactSpace X] : Good X ((𝓡∂ 1).boundary X) := by
  constructor
  · have cpt : IsCompact ((𝓡∂ 1).boundary X) :=
      (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 1) (M := X) (n := ∞) (by simp)).isCompact
    obtain ⟨t, _, ht⟩ := cpt.elim_nhds_subcover (fun p => (chartAt (EuclideanHalfSpace 1) p).source)
      fun p _ => (chartAt (EuclideanHalfSpace 1) p).open_source.mem_nhds (mem_chart_source _ p)
    have ht2 : ∀ p ∈ t, p ∈ (𝓡∂ 1).boundary X := by assumption
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (ht hq)
    have h1 := (bd_iff p q hqp).mp hq
    have h2 := (bd_iff p p (mem_chart_source _ p)).mp (ht2 p hp)
    have : q = p := by
      apply (chartAt (EuclideanHalfSpace 1) p).injOn hqp (mem_chart_source _ p)
      rw [← mk_self (chartAt _ p q), h1, ← mk_self (chartAt _ p p), h2]
    rw [this]
    exact hp
  · intro p hp U hU
    let c := chartAt (EuclideanHalfSpace 1) p
    have hps : p ∈ c.source := mem_chart_source _ p
    have h0 : mk 0 = c p := by rw [← (bd_iff p p hps).mp hp, mk_self]
    have hN : {r : ℝ | mk r ∈ c.target ∧ c.symm (mk r) ∈ U} ∈ 𝓝 (0 : ℝ) := by
      have h1 : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (mk 0) := by
        rw [h0]
        refine inter_mem (c.open_target.mem_nhds (c.map_source hps)) ?_
        apply (c.continuousAt_symm (c.map_source hps)).preimage_mem_nhds
        rw [c.left_inv hps]
        exact hU
      exact mk_cont.continuousAt.preimage_mem_nhds h1
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
    have hr {r : ℝ} (h1 : 0 ≤ r) (h2 : r < ε) : mk r ∈ c.target ∧ c.symm (mk r) ∈ U :=
      hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg h1]; exact h2)
    have cc : Continuous fun h : EuclideanHalfSpace 1 => h.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val
    let W : Set X := c.source ∩ c ⁻¹' {h | h.1 0 < ε}
    have hW : W ∈ 𝓝 p := by
      refine (c.isOpen_inter_preimage (isOpen_lt cc continuous_const)).mem_nhds ⟨hps, ?_⟩
      change (c p).1 0 < ε
      rw [(bd_iff p p hps).mp hp]
      exact hε
    have hWA : W \ (𝓡∂ 1).boundary X = (fun r => c.symm (mk r)) '' Ioo 0 ε := by
      ext q
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [bd_iff p q h1] at h3
        refine ⟨(c q).1 0, ⟨lt_of_le_of_ne (c q).2 (Ne.symm h3), h2⟩, ?_⟩
        change c.symm (mk ((c q).1 0)) = q
        rw [mk_self, c.left_inv h1]
      · rintro ⟨r, hr', rfl⟩
        have ht := (hr hr'.1.le hr'.2).1
        have hs := c.map_target ht
        refine ⟨⟨hs, ?_⟩, ?_⟩
        · change (c (c.symm (mk r))).1 0 < ε
          rw [c.right_inv ht, mk_coord hr'.1.le]
          exact hr'.2
        · rw [bd_iff p _ hs]
          change ¬ (c (c.symm (mk r))).1 0 = 0
          rw [c.right_inv ht, mk_coord hr'.1.le]
          exact hr'.1.ne'
    refine ⟨W, hW, ?_, ?_, ?_⟩
    · rintro q ⟨h1, h2⟩
      have := (hr (c q).2 h2).2
      rwa [mk_self, c.left_inv h1] at this
    · rw [hWA]
      refine isPreconnected_Ioo.image _ ?_
      exact c.continuousOn_symm.comp mk_cont.continuousOn fun r h => (hr h.1.le h.2).1
    · rw [hWA]
      exact (nonempty_Ioo.mpr hε).image _

end

end W4b508951

open W4b508951

theorem OMA.solution : type_of% @OMA.S_mo_508951_c2.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ e
  have gX : Good X ((𝓡∂ 1).boundary X) := good
  have gY : Good Y ((𝓡∂ 1).boundary Y) := good
  let e' : ↥((𝓡∂ 1).boundary X)ᶜ ≃ₜ ↥((𝓡∂ 1).boundary Y)ᶜ :=
    ((Homeomorph.setCongr ModelWithCorners.compl_boundary).trans e).trans
      (Homeomorph.setCongr ModelWithCorners.compl_boundary.symm)
  have conv (E : X ≃ₜ Y) (h : ∀ x : (𝓡∂ 1).interior X, E x = e x) :
      ∀ t : ↥((𝓡∂ 1).boundary X)ᶜ, E t = e' t :=
    fun t => h ⟨t.1, by rw [← ModelWithCorners.compl_boundary]; exact t.2⟩
  have conv' (E : X ≃ₜ Y) (h : ∀ t : ↥((𝓡∂ 1).boundary X)ᶜ, E t = e' t) :
      ∀ x : (𝓡∂ 1).interior X, E x = e x :=
    fun x => h ⟨x.1, by rw [ModelWithCorners.compl_boundary]; exact x.2⟩
  obtain ⟨E, hE⟩ := homeo gX gY e'
  refine ⟨⟨E, conv' E hE, fun F hF => uniq gX e' F E (conv F hF) hE⟩,
    fun F hF => carries e' F (conv F hF), ⟨?_⟩⟩
  exact (E.image _).trans (Homeomorph.setCongr (carries e' E hE))
