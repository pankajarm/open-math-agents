import OMAStatements.S_mo_489897
import Mathlib

namespace OMA.W279A

lemma sat_graph {R : Type*} [CommRing R] [IsDomain R] (s : R) :
    OMA.S_mo_489897.Saturated (OMA.S_mo_489897.graph s) := by
  intro c hc v hv
  change (c • v).2 = s * (c • v).1 at hv
  change v.2 = s * v.1
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at hv
  apply mul_left_cancel₀ hc
  rw [hv]; ring

lemma inf_bot {R : Type*} [CommRing R] [IsDomain R] (s : R) (hs : s ≠ 0) :
    OMA.S_mo_489897.graph (0 : R) ⊓ OMA.S_mo_489897.graph s = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf] at hv
  obtain ⟨h1, h2⟩ := hv
  change v.2 = 0 * v.1 at h1
  change v.2 = s * v.1 at h2
  rw [Submodule.mem_bot]
  have h3 : s * v.1 = 0 := by rw [← h2, h1]; ring
  have h4 : v.1 = 0 := (mul_eq_zero.mp h3).resolve_left hs
  ext
  · exact h4
  · simpa using h1

lemma coeff_ne (i : Fin 3) : OMA.S_mo_489897.sectionCoeff i ≠ 0 := by
  unfold OMA.S_mo_489897.sectionCoeff
  split
  · exact one_ne_zero
  · exact MvPolynomial.X_ne_zero _

end OMA.W279A

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  refine ⟨fun i => ⟨OMA.W279A.sat_graph _, OMA.W279A.sat_graph _,
    OMA.W279A.inf_bot _ (OMA.W279A.coeff_ne i)⟩, ?_⟩
  intro hsat
  have hne : ¬ ((0 : Fin 3) = 1) := by decide
  have hs : OMA.S_mo_489897.sectionCoeff 1 =
      (MvPolynomial.X ⟨0, hne⟩ : OMA.S_mo_489897.Chart 1) := by
    unfold OMA.S_mo_489897.sectionCoeff
    rw [dif_neg hne]
  have hmem : (MvPolynomial.X ⟨0, hne⟩ : OMA.S_mo_489897.Chart 1) •
      ((0, 1) : OMA.S_mo_489897.Chart 1 × OMA.S_mo_489897.Chart 1) ∈
      OMA.S_mo_489897.graph (0 : OMA.S_mo_489897.Chart 1) ⊔
        OMA.S_mo_489897.graph (OMA.S_mo_489897.sectionCoeff 1) := by
    rw [Submodule.mem_sup]
    refine ⟨(-1, 0), ?_, (1, MvPolynomial.X ⟨0, hne⟩), ?_, ?_⟩
    · change (0 : OMA.S_mo_489897.Chart 1) = 0 * (-1); ring
    · change MvPolynomial.X ⟨0, hne⟩ = OMA.S_mo_489897.sectionCoeff 1 * 1
      rw [hs]; ring
    · refine Prod.ext ?_ ?_
      · change (-1 : OMA.S_mo_489897.Chart 1) + 1 = MvPolynomial.X ⟨0, hne⟩ * 0; ring
      · change (0 : OMA.S_mo_489897.Chart 1) + MvPolynomial.X ⟨0, hne⟩ = MvPolynomial.X ⟨0, hne⟩ * 1
        ring
  have h1 := hsat _ (MvPolynomial.X_ne_zero _) _ hmem
  rw [Submodule.mem_sup] at h1
  obtain ⟨y, hy, z, hz, hyz⟩ := h1
  change y.2 = 0 * y.1 at hy
  change z.2 = OMA.S_mo_489897.sectionCoeff 1 * z.1 at hz
  rw [hs] at hz
  have h2 : y.2 + z.2 = 1 := by
    have := congrArg Prod.snd hyz
    simpa using this
  rw [hy, hz, zero_mul, zero_add] at h2
  have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h2
  simp at h3
