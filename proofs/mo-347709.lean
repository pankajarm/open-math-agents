import OMAStatements.S_mo_347709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  intro p G _ _ _ A _ _ s hs
  constructor
  · rintro ⟨H, hH⟩
    have h' : H.IsComplement' A := hH.symm
    let e := h'.QuotientMulEquiv
    have he : ∀ q, (QuotientGroup.mk' A ((e q : H) : G)) = q := fun q =>
      Subgroup.IsComplement.quotientGroupMk_leftQuotientEquiv h' q
    have hu : ∀ q, ((e q : H) : G) * (s q)⁻¹ ∈ A := by
      intro q
      rw [← QuotientGroup.eq_one_iff (N := A), QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      have h1 := he q
      have h2 := hs q
      simp only [QuotientGroup.mk'_apply] at h1 h2
      rw [h1, h2, mul_inv_cancel]
    refine ⟨fun q => ⟨_, hu q⟩, fun x y => ?_⟩
    simp only
    have hm : ((e (x * y) : H) : G) = ((e x : H) : G) * ((e y : H) : G) := by
      rw [map_mul]; rfl
    rw [hm]; group
  · rintro ⟨u, hu⟩
    let t : G ⧸ A →* G :=
      { toFun := fun q => (u q : G) * s q
        map_one' := by
          have h := hu 1 1
          simp only [mul_one] at h
          have h2 : (u 1 : G) * s 1 * ((u 1 : G) * s 1) = (u 1 : G) * s 1 := by
            calc _ = (u 1 : G) * (s 1 * (u 1 : G) * (s 1)⁻¹) * (s 1 * s 1 * (s 1)⁻¹) * s 1 := by
                  group
              _ = _ := by rw [h]
          exact mul_eq_left.mp h2
        map_mul' := by
          intro x y
          calc (u (x * y) : G) * s (x * y)
              = (u x : G) * (s x * (u y : G) * (s x)⁻¹) * (s x * s y * (s (x * y))⁻¹)
                  * s (x * y) := by rw [hu x y]
            _ = (u x : G) * s x * ((u y : G) * s y) := by group }
    have ht : ∀ q, QuotientGroup.mk' A (t q) = q := by
      intro q
      show QuotientGroup.mk' A ((u q : G) * s q) = q
      rw [map_mul, hs q, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr (u q).2, one_mul]
    refine ⟨t.range, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
    · rw [Subgroup.disjoint_def]
      rintro g hgA ⟨q, rfl⟩
      have h1 : q = 1 := by
        rw [← ht q, QuotientGroup.mk'_apply]
        exact (QuotientGroup.eq_one_iff _).mpr hgA
      rw [h1, map_one]
    · refine Set.eq_univ_iff_forall.mpr fun g => ?_
      refine ⟨g * (t (QuotientGroup.mk' A g))⁻¹, ?_, t (QuotientGroup.mk' A g), ⟨_, rfl⟩, by group⟩
      rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff (N := A), QuotientGroup.mk_mul,
        QuotientGroup.mk_inv]
      have := ht (QuotientGroup.mk' A g)
      rw [QuotientGroup.mk'_apply] at this
      rw [this]; simp
