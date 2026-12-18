import OMAStatements.S_mo_349494

open scoped BigOperators
open OMA.S_mo_349494

private lemma sectionTransfer_comp {R C : Type} [CommRing R] [PartialOrder C]
    (L : LocalCoefficients R C) {t u s : C} (htu : t ≤ u) (hus : u ≤ s)
    (x : L.sections s) :
    sectionTransfer L u t (sectionTransfer L s u x) = (L.restriction (htu.trans hus)).symm x := by
  simp only [sectionTransfer, dif_pos htu, dif_pos hus, LinearEquiv.coe_coe]
  rw [← L.restriction_trans htu hus]
  rfl

private lemma pointTransfer_eval {R C : Type} [CommRing R] [Fintype C] [PartialOrder C]
    {L : LocalCoefficients R C} (P : PointFibers L) (p : ∀ c, P.points c)
    (s t : C) (x : L.sections s) :
    pointTransfer P p s t (P.eval s (p s) x) = P.eval t (p t) (sectionTransfer L s t x) := by
  unfold pointTransfer sectionTransfer
  split_ifs with h
  · simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, closedEval,
      LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, L.restriction_refl,
      LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    apply LinearMap.ext
    intro x
    funext t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
      sectionBoundary, cellularBoundary, LinearMap.pi_apply, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
    have h1 : ∀ u : Cells K.dim (n + 1),
        K.sign n u t • sectionTransfer L u.val t.val
          (∑ s : Cells K.dim (n + 2), K.sign (n + 1) s u • sectionTransfer L s.val u.val (x s)) =
        ∑ s : Cells K.dim (n + 2),
          (K.sign n u t * K.sign (n + 1) s u) •
            sectionTransfer L u.val t.val (sectionTransfer L s.val u.val (x s)) := by
      intro u
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_zsmul, smul_smul]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hts : t.val ≤ s.val
    · have hterm : ∀ u : Cells K.dim (n + 1),
          (K.sign n u t * K.sign (n + 1) s u) •
            sectionTransfer L u.val t.val (sectionTransfer L s.val u.val (x s)) =
          (K.sign n u t * K.sign (n + 1) s u) • (L.restriction hts).symm (x s) := by
        intro u
        by_cases htu : t.val ≤ u.val
        · by_cases hus : u.val ≤ s.val
          · rw [sectionTransfer_comp L htu hus]
          · rw [K.nonface (n + 1) s u hus, mul_zero, zero_zsmul, zero_zsmul]
        · rw [K.nonface n u t htu, zero_mul, zero_zsmul, zero_zsmul]
      simp_rw [hterm]
      rw [← Finset.sum_smul, K.cancellation n s t, zero_zsmul]
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases htu : t.val ≤ u.val
      · have hus : ¬ u.val ≤ s.val := fun hus => hts (htu.trans hus)
        rw [K.nonface (n + 1) s u hus, mul_zero, zero_zsmul]
      · rw [K.nonface n u t htu, zero_mul, zero_zsmul]
  · intro P p n
    apply LinearMap.ext
    intro x
    funext t
    simp only [LinearMap.comp_apply, stratumEval,
      sectionBoundary, pointBoundary, cellularBoundary, LinearMap.pi_apply,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, pointTransfer_eval]
  · intro f
    constructor
    · intro h
      refine ⟨f 0, fun i => ?_⟩
      have hstep : ∀ k : ℤ, f (k - 1) = f k := fun k => sub_eq_zero.mp (h k)
      induction i using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        have h1 := hstep (n + 1)
        simp only [add_sub_cancel_right] at h1
        rw [← h1, ih]
      | pred n ih =>
        have h1 := hstep (-↑n)
        rw [← ih]
        simpa [sub_eq_add_neg] using h1
    · rintro ⟨a, ha⟩ i
      simp [lineBoundary, ha]
  · intro f hfin h
    have hstep : ∀ k : ℤ, f (k - 1) = f k := fun k => sub_eq_zero.mp (h k)
    have hconst : ∀ i : ℤ, f i = f 0 := by
      intro i
      induction i using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        have h1 := hstep (n + 1)
        simp only [add_sub_cancel_right] at h1
        rw [← h1, ih]
      | pred n ih =>
        have h1 := hstep (-↑n)
        rw [← ih]
        simpa [sub_eq_add_neg] using h1
    by_cases h0 : f 0 = 0
    · ext i
      rw [hconst i, h0]
      rfl
    · exfalso
      have hsupp : Function.support f = Set.univ := by
        ext i
        simp [Function.mem_support, hconst i, h0]
      rw [hsupp] at hfin
      exact Set.infinite_univ hfin
