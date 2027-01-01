import OMAStatements.S_mo_172584_c2
import Mathlib

namespace W4cMo172584

open Metric Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- Extend a self-map of `{0}ᶜ` by `0`. -/
noncomputable def ext0 (h : ({0}ᶜ : Set E) → ({0}ᶜ : Set E)) (v : E) : E :=
  if hv : v = 0 then 0 else (h ⟨v, hv⟩ : E)

theorem ext0_of_ne (h : ({0}ᶜ : Set E) → ({0}ᶜ : Set E)) {v : E} (hv : v ≠ 0) :
    ext0 h v = h ⟨v, hv⟩ := by
  unfold ext0; rw [dif_neg hv]

theorem ext0_norm (h : ({0}ᶜ : Set E) → ({0}ᶜ : Set E))
    (hn : ∀ x, ‖(h x : E)‖ = ‖(x : E)‖) (v : E) : ‖ext0 h v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [ext0]
  · rw [ext0_of_ne h hv, hn]

theorem ext0_continuous (h : ({0}ᶜ : Set E) → ({0}ᶜ : Set E)) (hc : Continuous h)
    (hn : ∀ x, ‖(h x : E)‖ = ‖(x : E)‖) : Continuous (ext0 h) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, show ext0 h 0 = 0 by simp [ext0]]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [ext0_norm h hn]
    exact tendsto_norm_zero
  · have hon : ContinuousOn (ext0 h) ({0}ᶜ : Set E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict ({0}ᶜ : Set E) (ext0 h) = fun x => (h x : E) := by
        funext x
        exact ext0_of_ne h x.2
      rw [this]
      exact continuous_subtype_val.comp hc
    exact hon.continuousAt (isOpen_compl_singleton.mem_nhds hv)

theorem ext0_inv (h : ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E)) (v : E) :
    ext0 h.symm (ext0 h v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [ext0]
  · rw [ext0_of_ne h hv, ext0_of_ne h.symm (h ⟨v, hv⟩).2]
    simp

/-- A norm-preserving homeomorphism of `{0}ᶜ` extends to a homeomorphism of `E`. -/
noncomputable def extHomeo (h : ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E))
    (hn : ∀ x, ‖(h x : E)‖ = ‖(x : E)‖) : E ≃ₜ E where
  toFun := ext0 h
  invFun := ext0 h.symm
  left_inv := ext0_inv h
  right_inv v := by simpa using ext0_inv h.symm v
  continuous_toFun := ext0_continuous h h.continuous hn
  continuous_invFun := by
    apply ext0_continuous h.symm h.symm.continuous
    intro x
    rw [← hn (h.symm x)]
    simp

/-- The cone on a homeomorphism of the unit sphere, as a homeomorphism of `{0}ᶜ`. -/
noncomputable def coneC (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) :
    ({0}ᶜ : Set E) ≃ₜ ({0}ᶜ : Set E) :=
  (homeomorphUnitSphereProd E).trans
    ((f.prodCongr (Homeomorph.refl _)).trans (homeomorphUnitSphereProd E).symm)

theorem coneC_coe (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : ({0}ᶜ : Set E)) :
    (coneC f x : E) = ‖(x : E)‖ • (f (homeomorphUnitSphereProd E x).1 : E) := by
  simp only [coneC, Homeomorph.trans_apply, homeomorphUnitSphereProd_symm_apply_coe]
  rw [← homeomorphUnitSphereProd_apply_snd_coe]
  rfl

theorem coneC_norm (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (x : ({0}ᶜ : Set E)) :
    ‖(coneC f x : E)‖ = ‖(x : E)‖ := by
  rw [coneC_coe, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

end W4cMo172584

open W4cMo172584 in
theorem OMA.solution : type_of% @OMA.S_mo_172584_c2.main := by
  intro n f
  refine ⟨extHomeo (coneC f) (coneC_norm f), ?_, ?_⟩
  · intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin (n+1)))‖ = 1 := by simp
    have h0 : (x : EuclideanSpace ℝ (Fin (n+1))) ≠ 0 := by
      intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
    change ext0 (coneC f) x = f x
    rw [ext0_of_ne _ h0, coneC_coe]
    have key : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (n+1))) ⟨x, h0⟩).1 = x :=
      Subtype.ext (by simp [hx])
    rw [key]
    simp [hx]
  · intro v
    exact ext0_norm _ (coneC_norm f) v
