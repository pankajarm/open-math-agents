import OMAStatements.S_mo_500316
import Mathlib

namespace OMA.P500316
open OMA.S_mo_500316

lemma halfspace_hull (t : Finset Pt) (u : Pt) (K : ℝ) (h : ∀ v ∈ t, K ≤ inner ℝ u v) :
    ∀ z ∈ convexHull ℝ (t : Set Pt), K ≤ inner ℝ u z := by
  have hc : Convex ℝ ((innerₛₗ ℝ u) ⁻¹' Set.Ici K) := (convex_Ici K).linear_preimage _
  have hsub : (t : Set Pt) ⊆ (innerₛₗ ℝ u) ⁻¹' Set.Ici K := by
    intro v hv
    exact h v hv
  intro z hz
  exact convexHull_min hsub hc hz

lemma key (S : Finset Pt) (hS : NoFourConcyclic S) (t1 t2 : Finset Pt)
    (h1 : IsDelaunayTriangle S t1) (h2 : IsDelaunayTriangle S t2) (z : Pt)
    (hz1 : z ∈ interior (convexHull ℝ (t1 : Set Pt))) (hz2 : z ∈ convexHull ℝ (t2 : Set Pt)) :
    t1 = t2 := by
  obtain ⟨hs1, hc1, -, c1, r1, hv1, he1⟩ := h1
  obtain ⟨hs2, hc2, -, c2, r2, hv2, he2⟩ := h2
  set u : Pt := c1 - c2 with hu
  set K : ℝ := (‖c2‖ ^ 2 - r2 ^ 2 - ‖c1‖ ^ 2 + r1 ^ 2) / 2 with hK
  have expand : ∀ v : Pt, ‖v - c2‖ ^ 2 - r2 ^ 2 - (‖v - c1‖ ^ 2 - r1 ^ 2) = 2 * (inner ℝ u v + K) := by
    intro v
    rw [norm_sub_sq_real, norm_sub_sq_real, hu, inner_sub_left, real_inner_comm c1 v,
      real_inner_comm c2 v, hK]
    ring
  have hr1 : 0 ≤ r1 := by
    obtain ⟨v, hv⟩ : t1.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hv1 v hv]; exact dist_nonneg
  have hr2 : 0 ≤ r2 := by
    obtain ⟨v, hv⟩ : t2.Nonempty := Finset.card_pos.mp (by omega)
    rw [← hv2 v hv]; exact dist_nonneg
  have A : ∀ v ∈ t1, -K ≤ inner ℝ u v := by
    intro v hv
    have e1 : ‖v - c1‖ = r1 := by rw [← dist_eq_norm]; exact hv1 v hv
    have e2 : r2 ≤ ‖v - c2‖ := by rw [← dist_eq_norm]; exact he2 v (hs1 hv)
    have := expand v
    rw [e1] at this
    nlinarith
  have B : ∀ v ∈ t2, K ≤ inner ℝ (-u) v := by
    intro v hv
    have e2 : ‖v - c2‖ = r2 := by rw [← dist_eq_norm]; exact hv2 v hv
    have e1 : r1 ≤ ‖v - c1‖ := by rw [← dist_eq_norm]; exact he1 v (hs2 hv)
    have := expand v
    rw [e2] at this
    rw [inner_neg_left]
    nlinarith
  have A' := halfspace_hull t1 u (-K) A
  have B' := halfspace_hull t2 (-u) K B
  have hz0 : inner ℝ u z + K = 0 := by
    have a := A' z (interior_subset hz1)
    have b := B' z hz2
    rw [inner_neg_left] at b
    linarith
  have hu0 : u = 0 := by
    by_contra hne
    have hd : 0 < ‖u‖ := norm_pos_iff.mpr hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1
    set δ : ℝ := ε / (2 * ‖u‖) with hδ
    have hδpos : 0 < δ := by positivity
    have hmem : z - δ • u ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      rw [hδ]
      field_simp
      linarith
    have := A' _ (interior_subset (hball hmem))
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at this
    have : 0 < δ * ‖u‖ ^ 2 := by positivity
    linarith
  have hc : c1 = c2 := sub_eq_zero.mp hu0
  have hr : r1 = r2 := by
    have : K = 0 := by rw [hu0, inner_zero_left] at hz0; linarith
    rw [hK, hc] at this
    have : r1 ^ 2 = r2 ^ 2 := by linarith
    nlinarith
  subst hc; subst hr
  have hsub : t1 ∪ t2 ⊆ S.filter (fun q => dist q c1 = r1) := by
    intro q hq
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hq with h | h
    · exact ⟨hs1 h, hv1 q h⟩
    · exact ⟨hs2 h, hv2 q h⟩
  have hcard : (t1 ∪ t2).card ≤ 3 := (Finset.card_le_card hsub).trans (hS c1 r1)
  have e1 : t1 = t1 ∪ t2 :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have e2 : t2 = t1 ∪ t2 :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  rw [e1, ← e2]

lemma interior_nonempty (S t : Finset Pt) (h : IsDelaunayTriangle S t) :
    (interior (convexHull ℝ (t : Set Pt))).Nonempty := by
  obtain ⟨-, hc, hai, -⟩ := h
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have := (hai.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr (by
    simp [hc])
  simpa using this

lemma erase_delaunay (P t : Finset Pt) (p : Pt) (hp : p ∉ t) (h : IsDelaunayTriangle P t) :
    IsDelaunayTriangle (P.erase p) t := by
  obtain ⟨hs, hc, hai, c, r, hv, he⟩ := h
  refine ⟨?_, hc, hai, c, r, hv, fun q hq => he q (Finset.mem_of_mem_erase hq)⟩
  intro q hq
  exact Finset.mem_erase.mpr ⟨fun h => hp (h ▸ hq), hs hq⟩

lemma noFour_erase (P : Finset Pt) (p : Pt) (h : NoFourConcyclic P) : NoFourConcyclic (P.erase p) :=
  fun c r => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset p P))).trans (h c r)

end OMA.P500316

theorem OMA.solution : type_of% @OMA.S_mo_500316.main := by
  intro P p hpP _ hgen T T' hT hT'
  have hgen' := OMA.P500316.noFour_erase P p hgen
  refine ⟨?_, ?_⟩
  · intro t ht htn
    by_cases hp : p ∈ t
    · intro z hz
      simp only [OMA.S_mo_500316.starRegion, Set.mem_iUnion]
      exact ⟨t, ht, hp, hz⟩
    · exfalso
      have hd := OMA.P500316.erase_delaunay P t p hp (hT.1 t ht)
      obtain ⟨z, hz⟩ := OMA.P500316.interior_nonempty _ _ hd
      have hz' : z ∈ convexHull ℝ ((P.erase p : Finset _) : Set OMA.S_mo_500316.Pt) :=
        convexHull_mono (by exact_mod_cast hd.1) (interior_subset hz)
      rw [← hT'.2.1] at hz'
      simp only [Set.mem_iUnion] at hz'
      obtain ⟨t', ht', hzt'⟩ := hz'
      have := OMA.P500316.key _ hgen' t t' hd (hT'.1 t' ht') z hz hzt'
      exact htn (this ▸ ht')
  · intro t ht htn
    have hd := hT'.1 t ht
    have hint : interior (convexHull ℝ (t : Set OMA.S_mo_500316.Pt)) ⊆
        OMA.S_mo_500316.starRegion T p := by
      intro z hz
      have hz' : z ∈ convexHull ℝ ((P : Finset _) : Set OMA.S_mo_500316.Pt) :=
        convexHull_mono (by
          intro q hq
          exact Finset.mem_of_mem_erase (hd.1 hq)) (interior_subset hz)
      rw [← hT.2.1] at hz'
      simp only [Set.mem_iUnion] at hz'
      obtain ⟨s, hs, hzs⟩ := hz'
      by_cases hp : p ∈ s
      · simp only [OMA.S_mo_500316.starRegion, Set.mem_iUnion]
        exact ⟨s, hs, hp, hzs⟩
      · exfalso
        have hsd := OMA.P500316.erase_delaunay P s p hp (hT.1 s hs)
        have := OMA.P500316.key _ hgen' t s hd hsd z hz hzs
        exact htn (this ▸ hs)
    have hclosed : IsClosed (OMA.S_mo_500316.starRegion T p) := by
      unfold OMA.S_mo_500316.starRegion
      refine Set.Finite.isClosed_biUnion (Finset.finite_toSet T) (fun s _ => ?_)
      exact isClosed_iUnion_of_finite (fun _ => s.finite_toSet.isClosed_convexHull (𝕜 := ℝ))
    have hne := OMA.P500316.interior_nonempty _ _ hd
    have hcl := Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ)
      (convex_convexHull ℝ (t : Set OMA.S_mo_500316.Pt)) hne
    calc convexHull ℝ (t : Set OMA.S_mo_500316.Pt)
        ⊆ closure (convexHull ℝ (t : Set OMA.S_mo_500316.Pt)) := subset_closure
      _ = closure (interior (convexHull ℝ (t : Set OMA.S_mo_500316.Pt))) := hcl.symm
      _ ⊆ _ := closure_minimal hint hclosed

