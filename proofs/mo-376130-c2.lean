import OMAStatements.S_mo_376130_c2
import Mathlib

open Module OMA.S_mo_376130_c2

namespace TwoVect

variable {K V₂ V₁ : Type} [Field K] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₁] [Module K V₁]

private lemma cx (d : V₂ →ₗ[K] V₁) :
    LinearMap.range (homotopyMap d) ≤ LinearMap.ker (defectMap d) := by
  rintro _ ⟨h, rfl⟩
  rw [LinearMap.mem_ker]
  ext x
  simp [homotopyMap, defectMap]

/-- a map from the cokernel to the kernel is a self-homotopy -/
private def toKer (d : V₂ →ₗ[K] V₁) :
    ((V₁ ⧸ LinearMap.range d) →ₗ[K] LinearMap.ker d) →ₗ[K] LinearMap.ker (homotopyMap d) where
  toFun g := ⟨(LinearMap.ker d).subtype ∘ₗ g ∘ₗ (LinearMap.range d).mkQ, by
    rw [LinearMap.mem_ker]
    refine Prod.ext ?_ ?_
    · ext x
      have : (LinearMap.range d).mkQ (d x) = 0 := by simp
      simp only [homotopyMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, this, map_zero]
      rfl
    · ext x
      exact (g ((LinearMap.range d).mkQ x)).2⟩
  map_add' g g' := rfl
  map_smul' a g := rfl

/-- self-homotopies are the maps from the cokernel to the kernel -/
private noncomputable def kerEquiv (d : V₂ →ₗ[K] V₁) :
    ((V₁ ⧸ LinearMap.range d) →ₗ[K] LinearMap.ker d) ≃ₗ[K] LinearMap.ker (homotopyMap d) := by
  have key (h : LinearMap.ker (homotopyMap d)) : h.1 ∘ₗ d = 0 ∧ d ∘ₗ h.1 = 0 := by
    have := h.2
    rw [LinearMap.mem_ker] at this
    exact Prod.mk.inj this
  refine LinearEquiv.ofBijective (toKer d) ⟨?_, ?_⟩
  · intro g g' e
    have e' := congrArg Subtype.val e
    ext x
    exact LinearMap.congr_fun e' x
  · intro h
    refine ⟨(LinearMap.range d).liftQ (h.1.codRestrict (LinearMap.ker d)
      (fun x => LinearMap.congr_fun (key h).2 x)) ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact Subtype.ext (LinearMap.congr_fun (key h).1 x)
    · apply Subtype.ext
      ext x
      rfl

/-- restrict to the kernel and project to the cokernel -/
private def resMap (d : V₂ →ₗ[K] V₁) :
    (V₂ →ₗ[K] V₁) →ₗ[K] (LinearMap.ker d →ₗ[K] (V₁ ⧸ LinearMap.range d)) where
  toFun g := (LinearMap.range d).mkQ ∘ₗ g ∘ₗ (LinearMap.ker d).subtype
  map_add' g h := by ext; simp
  map_smul' a g := by ext; simp

private lemma res_surj (d : V₂ →ₗ[K] V₁) : Function.Surjective (resMap d) := by
  intro t
  obtain ⟨p, hp⟩ := (LinearMap.ker d).exists_isCompl
  obtain ⟨s, hs⟩ := (LinearMap.range d).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  obtain ⟨r, hr⟩ := (LinearMap.ker d).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
  refine ⟨s ∘ₗ t ∘ₗ r, ?_⟩
  apply LinearMap.ext
  intro x
  have h1 := LinearMap.congr_fun hr x
  have h2 := LinearMap.congr_fun hs (t x)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
  simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, h1, h2]

private lemma range_eq (d : V₂ →ₗ[K] V₁) :
    LinearMap.range (defectMap d) = LinearMap.ker (resMap d) := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    have hx : d x.1 = 0 := x.2
    simp [resMap, defectMap, hx]
  · intro g hg
    rw [LinearMap.mem_ker] at hg
    have hg' : ∀ x ∈ LinearMap.ker d, g x ∈ LinearMap.range d := by
      intro x hx
      have := LinearMap.congr_fun hg ⟨x, hx⟩
      simpa [resMap] using this
    -- a section `s` of `d` on its image, and a retraction `q` onto the image
    obtain ⟨s, hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
    obtain ⟨q, hq⟩ := (LinearMap.range d).subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (Submodule.injective_subtype _))
    have hs' (y : LinearMap.range d) : d (s y) = y :=
      congrArg Subtype.val (LinearMap.congr_fun hs y)
    have hq' (y : LinearMap.range d) : q y = y := LinearMap.congr_fun hq y
    let e : V₂ →ₗ[K] V₂ := s ∘ₗ d.rangeRestrict
    have he (x : V₂) : d (e x) = d x := hs' (d.rangeRestrict x)
    refine ⟨(-(s ∘ₗ q ∘ₗ g ∘ₗ (LinearMap.id - e)), g ∘ₗ s ∘ₗ q), ?_⟩
    ext x
    have h1 : q (d x) = d.rangeRestrict x := hq' (d.rangeRestrict x)
    have h2 : g (x - e x) ∈ LinearMap.range d := hg' _ (by simp [he])
    have h3 : d (s (q (g (x - e x)))) = g (x - e x) := by
      rw [hs']
      exact congrArg Subtype.val (hq' ⟨_, h2⟩)
    change g (s (q (d x))) - d (-(s (q (g (x - e x))))) = g x
    rw [h1, map_neg, h3, map_sub]
    change g (e x) - -(g x - g (e x)) = g x
    abel

end TwoVect

open TwoVect in
theorem OMA.solution : type_of% @OMA.S_mo_376130_c2.main := by
  intro K V₂ V₁ _ _ _ _ _ _ _ d
  have a1 : hNeg d = finrank K (LinearMap.ker d) * finrank K (V₁ ⧸ LinearMap.range d) := by
    rw [hNeg, ← (kerEquiv d).finrank_eq, finrank_linearMap, mul_comm]
  have a2 : hOne d = finrank K (LinearMap.ker d) * finrank K (V₁ ⧸ LinearMap.range d) := by
    rw [hOne, range_eq, ((resMap d).quotKerEquivOfSurjective (res_surj d)).finrank_eq,
      finrank_linearMap]
  have b1 := (homotopyMap d).finrank_range_add_finrank_ker
  have b2 := (defectMap d).finrank_range_add_finrank_ker
  have b3 := (LinearMap.range (defectMap d)).finrank_quotient_add_finrank
  have b4 := ((LinearMap.range (homotopyMap d)).submoduleOf
    (LinearMap.ker (defectMap d))).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (cx d)).finrank_eq] at b4
  have b5 := d.finrank_range_add_finrank_ker
  have b6 := (LinearMap.range d).finrank_quotient_add_finrank
  rw [finrank_prod, finrank_linearMap, finrank_linearMap] at b2
  rw [finrank_linearMap] at b1 b3
  change hNeg d = _ at a1
  change finrank K _ + hNeg d = _ at b1
  change hOne d + _ = _ at b3
  change hZero d + _ = _ at b4
  have a3 : (hZero d : ℤ) =
      finrank K (LinearMap.ker d) ^ 2 + finrank K (V₁ ⧸ LinearMap.range d) ^ 2 := by
    rw [a1] at b1
    rw [a2] at b3
    zify at b1 b2 b3 b4 b5 b6
    rw [← b5, ← b6] at b1 b2 b3
    linear_combination b4 + b2 - b1 - b3
  have a3' : hZero d = finrank K (LinearMap.ker d) ^ 2 + finrank K (V₁ ⧸ LinearMap.range d) ^ 2 := by
    exact_mod_cast a3
  refine ⟨cx d, a1, a3', a2, ?_, ?_, ?_⟩
  · rw [a1, a2, a3, ← b5, ← b6]
    push_cast
    ring
  · rw [a1, a2, a3']
    ring
  · constructor
    · intro h
      have h0 : (hZero d : ℤ) = 0 := by linarith
      rw [a3] at h0
      have k0 : finrank K (LinearMap.ker d) = 0 := by
        have : (finrank K (LinearMap.ker d) : ℤ) = 0 := by nlinarith
        exact_mod_cast this
      have c0 : finrank K (V₁ ⧸ LinearMap.range d) = 0 := by
        have : (finrank K (V₁ ⧸ LinearMap.range d) : ℤ) = 0 := by nlinarith
        exact_mod_cast this
      refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp k0),
        LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))⟩
    · rintro ⟨hi, hs⟩
      have k0 : finrank K (LinearMap.ker d) = 0 := by
        rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot]
      have r0 : finrank K (LinearMap.range d) = finrank K V₁ := by
        rw [LinearMap.range_eq_top.mpr hs, finrank_top]
      have c0 : finrank K (V₁ ⧸ LinearMap.range d) = 0 := by omega
      have : hZero d = 0 := by rw [a3', k0, c0]; rfl
      rw [this]
      push_cast
      ring
