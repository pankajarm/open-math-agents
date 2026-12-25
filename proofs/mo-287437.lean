import OMAStatements.S_mo_287437
import Mathlib

open Metric Bornology Filter Topology

namespace OMA_H_S

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma key (L : E →L[ℝ] F) (c : E → F) [FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F))]
    (hL : IsClosed (Set.range L)) (hc : ∀ r, IsCompact (closure (c '' closedBall 0 r)))
    (x : ℕ → E) (r : ℝ) (hx : ∀ n, ‖x n‖ ≤ r) (y : F)
    (hy : Tendsto (fun n => L (x n) + c (x n)) atTop (𝓝 y)) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  have hm : ∀ n, c (x n) ∈ closure (c '' closedBall 0 r) := fun n =>
    subset_closure ⟨x n, by simpa using hx n, rfl⟩
  obtain ⟨z, _, φ, hφ, hz⟩ := (hc r).tendsto_subseq hm
  have hLx : Tendsto (fun n => L (x (φ n))) atTop (𝓝 (y - z)) := by
    have := (hy.comp hφ.tendsto_atTop).sub hz
    simpa [Function.comp_def] using this
  let K := LinearMap.ker (L : E →ₗ[ℝ] F)
  have : CompleteSpace K := FiniteDimensional.complete ℝ K
  let M : Kᗮ →L[ℝ] F := L.comp Kᗮ.subtypeL
  have hd : ∀ v : E, v - K.starProjection v ∈ Kᗮ := fun v => K.sub_starProjection_mem_orthogonal v
  have hLd : ∀ v : E, L (v - K.starProjection v) = L v := by
    intro v
    have h0 : L (K.starProjection v) = 0 := by
      have := K.starProjection_apply_mem v
      exact this
    rw [map_sub, h0, sub_zero]
  have hMinj : LinearMap.ker (M : Kᗮ →ₗ[ℝ] F) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 : (v : E) ∈ K := hv
    have h2 := v.2 (v : E) h1
    have : (v : E) = 0 := inner_self_eq_zero.mp h2
    exact Subtype.ext this
  have hMr : Set.range M = Set.range L := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨⟨_, hd v⟩, hLd v⟩
  have : CompleteSpace Kᗮ := (Submodule.isClosed_orthogonal K).completeSpace_coe
  obtain ⟨C, hC⟩ := M.antilipschitz_of_injective_of_isClosed_range
    (LinearMap.ker_eq_bot.mp hMinj) (hMr.symm ▸ hL)
  have hemb := hC.isClosedEmbedding M.uniformContinuous
  have hmem : y - z ∈ Set.range M := by
    rw [hMr]
    exact hL.mem_of_tendsto hLx (Eventually.of_forall fun n => ⟨_, rfl⟩)
  obtain ⟨w, hw⟩ := hmem
  have hw' : Tendsto (fun n => (⟨_, hd (x (φ n))⟩ : Kᗮ)) atTop (𝓝 w) := by
    rw [hemb.isInducing.tendsto_nhds_iff, hw]
    refine hLx.congr fun n => ?_
    exact (hLd _).symm
  have hw'' := (continuous_subtype_val.tendsto w).comp hw'
  have hk : ∀ n, (K.orthogonalProjectionOnto (x (φ n))) ∈ closedBall (0 : K) r := by
    intro n
    rw [mem_closedBall_zero_iff]
    exact (K.norm_orthogonalProjectionOnto_apply_le _).trans (hx _)
  have : ProperSpace K := FiniteDimensional.proper ℝ K
  obtain ⟨k, _, ψ, hψ, hk'⟩ := (isCompact_closedBall (0 : K) r).tendsto_subseq hk
  refine ⟨(k : E) + w, φ ∘ ψ, hφ.comp hψ, ?_⟩
  have := ((continuous_subtype_val.tendsto k).comp hk').add (hw''.comp hψ.tendsto_atTop)
  refine this.congr fun n => ?_
  exact add_sub_cancel (K.starProjection (x (φ (ψ n)))) (x (φ (ψ n)))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_287437.main := by
  intro E F _ _ _ _ _ _ L c hk hL hc hcomp
  have hf : Continuous (fun x => L x + c x) := L.continuous.add hc
  have p1 : ∀ r K, IsCompact K → IsCompact (closedBall 0 r ∩ {x | L x + c x ∈ K}) := by
    intro r K hK
    apply IsSeqCompact.isCompact
    intro x hx
    obtain ⟨y, hyK, φ, hφ, hy⟩ := hK.tendsto_subseq (fun n => (hx n).2)
    obtain ⟨a, ψ, hψ, ha⟩ := OMA_H_S.key L c hL hcomp (x ∘ φ) r
      (fun n => by simpa using (hx (φ n)).1) y hy
    refine ⟨a, ?_, φ ∘ ψ, hφ.comp hψ, ha⟩
    exact (isClosed_closedBall.inter (hK.isClosed.preimage hf)).mem_of_tendsto ha
      (Eventually.of_forall fun n => hx _)
  have p2 : IsCompact {x | L x + c x = 0} ↔ IsBounded {x | L x + c x = 0} := by
    refine ⟨fun h => h.isBounded, fun h => ?_⟩
    obtain ⟨r, hr⟩ := h.subset_closedBall 0
    have := p1 r {0} isCompact_singleton
    have e : closedBall 0 r ∩ {x | L x + c x ∈ ({0} : Set F)} = {x | L x + c x = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.2, fun h => ⟨hr h, h⟩⟩
    rwa [e] at this
  refine ⟨p1, p2, ?_, ?_⟩
  · intro S hS hSb hne
    obtain ⟨r, hr⟩ := hSb.subset_closedBall 0
    have hδ : ∃ δ > 0, ∀ x ∈ S, δ ≤ ‖L x + c x‖ := by
      by_contra h
      push Not at h
      choose x hxS hx using fun n : ℕ => h (1 / (n + 1)) (by positivity)
      have h0 : Tendsto (fun n => L (x n) + c (x n)) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨a, ψ, hψ, ha⟩ := OMA_H_S.key L c hL hcomp x r
        (fun n => by simpa using hr (hxS n)) 0 h0
      have haS : a ∈ S := hS.mem_of_tendsto ha (Eventually.of_forall fun n => hxS _)
      exact hne a haS (tendsto_nhds_unique ((hf.tendsto a).comp ha) (h0.comp hψ.tendsto_atTop))
    obtain ⟨δ, hδ, hb⟩ := hδ
    obtain ⟨t, _, htf, hcov⟩ := finite_approx_of_totallyBounded
      ((hcomp r).totallyBounded.subset subset_closure) (δ / 3) (by positivity)
    refine ⟨Submodule.span ℝ t, FiniteDimensional.span_of_finite ℝ htf, ?_⟩
    intro W W' _ _ hW hW' s hs x hx h0
    have app : ∀ (V : Submodule ℝ F) [FiniteDimensional ℝ V], Submodule.span ℝ t ≤ V →
        ‖V.starProjection (c x) - c x‖ ≤ δ / 3 := by
      intro V _ hV
      have := hcov (Set.mem_image_of_mem c (hr hx))
      simp only [Set.mem_iUnion, mem_ball] at this
      obtain ⟨y, hy, hd⟩ := this
      have hyV : y ∈ V := hV (Submodule.subset_span hy)
      rw [norm_sub_rev, V.starProjection_minimal]
      refine le_trans (ciInf_le ⟨0, ?_⟩ (⟨y, hyV⟩ : V)) ?_
      · rintro _ ⟨z, rfl⟩; exact norm_nonneg _
      · rw [← dist_eq_norm]; exact hd.le
    have a1 := app W hW
    have a2 := app W' hW'
    have hcv := (convex_closedBall (c x) (δ / 3))
      (mem_closedBall_iff_norm.mpr a1) (mem_closedBall_iff_norm.mpr a2)
      (sub_nonneg.mpr hs.2) hs.1 (by ring)
    rw [mem_closedBall_iff_norm] at hcv
    have h1 := hb x hx
    have e : L x + c x = c x - ((1 - s) • W.starProjection (c x) + s • W'.starProjection (c x)) := by
      rw [eq_neg_of_add_eq_zero_left h0]; abel
    rw [e, norm_sub_rev] at h1
    linarith
  · intro hnc
    have hu : ∀ r : ℝ, ∃ x, L x + c x = 0 ∧ r < ‖x‖ := by
      intro r
      by_contra h
      push Not at h
      apply hnc
      rw [p2]
      exact (isBounded_closedBall (x := (0 : E)) (r := r)).subset fun x hx => by
        simpa using h x hx
    refine ⟨hu, fun ht => ?_⟩
    have h1 : ∀ᶠ y in cobounded F, y ≠ 0 :=
      (eventually_cobounded_le_norm (E := F) 1).mono fun y hy h => by
        rw [h, norm_zero] at hy; linarith
    have h2 := ht.eventually h1
    rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at h2
    obtain ⟨R, hR⟩ := h2
    obtain ⟨x, hx, hxr⟩ := hu R
    exact hR ‖x‖ hxr.le x rfl hx
