import OMAStatements.S_mo_141951
import Mathlib

namespace OMA.W3008

open PowerSeries

noncomputable def gg : OMA.S_mo_141951.Matrix₂ := ⟨1, X, X, 1 + X ^ 2⟩

noncomputable def hh : OMA.S_mo_141951.Matrix₂ := ⟨1, 1, X ^ 2, 1 + X ^ 2⟩

noncomputable def phi :
    OMA.S_mo_141951.LinearForms →ₗ[OMA.S_mo_141951.R] OMA.S_mo_141951.R where
  toFun v := v.2.1 - X ^ 2 * (v.1 - v.2.2)
  map_add' := by
    intro u v
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro r v
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

lemma rel_hh_eq : OMA.S_mo_141951.relations hh = LinearMap.ker phi := by
  apply le_antisymm
  · rw [OMA.S_mo_141951.relations, Submodule.span_le]
    rintro v (rfl | rfl | rfl) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, phi, LinearMap.coe_mk, AddHom.coe_mk,
        OMA.S_mo_141951.relation₁, OMA.S_mo_141951.relation₂, OMA.S_mo_141951.relation₃,
        hh] <;> ring
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hv' : v = v.1 • OMA.S_mo_141951.relation₂ hh +
        (-v.2.2) • OMA.S_mo_141951.relation₁ hh := by
      obtain ⟨w, y, z⟩ := v
      simp only [OMA.S_mo_141951.relation₁, OMA.S_mo_141951.relation₂, hh, Prod.smul_mk,
        smul_eq_mul, Prod.mk_add_mk] at hv ⊢
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp only
        linear_combination hv
      · simp
    rw [hv', OMA.S_mo_141951.relations]
    apply add_mem
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      simp
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      simp

lemma defect_hh : OMA.S_mo_141951.defect hh = 0 := by
  rw [OMA.S_mo_141951.defect, Module.length_eq_zero_iff]
  constructor
  intro p q
  have key : ∀ x : Submodule.torsion OMA.S_mo_141951.R (OMA.S_mo_141951.Cotangent hh),
      x = 0 := by
    rintro ⟨x, hx⟩
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, rel_hh_eq,
      LinearMap.mem_ker, Submonoid.smul_def, LinearMap.map_smul, smul_eq_mul] at ha
    have hv : phi v = 0 := by
      exact (mul_eq_zero.mp ha).resolve_left (nonZeroDivisors.coe_ne_zero a)
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    rw [Submodule.Quotient.mk_eq_zero, rel_hh_eq, LinearMap.mem_ker]
    exact hv
  rw [key p, key q]

lemma defect_gg : OMA.S_mo_141951.defect gg ≠ 0 := by
  rw [OMA.S_mo_141951.defect, Ne, Module.length_eq_zero_iff, not_subsingleton_iff_nontrivial]
  let v : OMA.S_mo_141951.LinearForms := (0, 1, -1)
  have hmem : (Submodule.Quotient.mk v : OMA.S_mo_141951.Cotangent gg) ∈
      Submodule.torsion OMA.S_mo_141951.R (OMA.S_mo_141951.Cotangent gg) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨X, mem_nonZeroDivisors_of_ne_zero X_ne_zero⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have : (X : OMA.S_mo_141951.R) • v = OMA.S_mo_141951.relation₁ gg := by
      simp [v, OMA.S_mo_141951.relation₁, gg]
    rw [this, OMA.S_mo_141951.relations]
    apply Submodule.subset_span
    simp
  have hne : (Submodule.Quotient.mk v : OMA.S_mo_141951.Cotangent gg) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    let psi : OMA.S_mo_141951.LinearForms →ₗ[OMA.S_mo_141951.R] OMA.S_mo_141951.R :=
      LinearMap.fst OMA.S_mo_141951.R OMA.S_mo_141951.R OMA.S_mo_141951.R ∘ₗ
        LinearMap.snd OMA.S_mo_141951.R OMA.S_mo_141951.R
          (OMA.S_mo_141951.R × OMA.S_mo_141951.R)
    have hle : OMA.S_mo_141951.relations gg ≤
        Submodule.comap psi (RingHom.ker (constantCoeff (R := ℂ))) := by
      rw [OMA.S_mo_141951.relations, Submodule.span_le]
      rintro w (rfl | rfl | rfl) <;>
        simp [psi, OMA.S_mo_141951.relation₁, OMA.S_mo_141951.relation₂,
          OMA.S_mo_141951.relation₃, gg]
    have := hle h
    simp [psi, v] at this
  exact ⟨⟨⟨_, hmem⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩

end OMA.W3008

theorem OMA.solution : type_of% @OMA.S_mo_141951.main := by
  refine ⟨OMA.W3008.gg, OMA.W3008.hh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_141951.det, OMA.W3008.gg]
    ring
  · simp only [OMA.S_mo_141951.det, OMA.W3008.hh]
    ring
  · have : OMA.S_mo_141951.discriminant OMA.W3008.gg =
        PowerSeries.X ^ 2 * (PowerSeries.C (4 : ℂ) + PowerSeries.X ^ 2) := by
      simp only [OMA.S_mo_141951.discriminant, OMA.W3008.gg, map_ofNat]
      ring
    rw [this]
    refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) ?_
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  · have : OMA.S_mo_141951.discriminant OMA.W3008.hh =
        PowerSeries.X ^ 2 * (PowerSeries.C (4 : ℂ) + PowerSeries.X ^ 2) := by
      simp only [OMA.S_mo_141951.discriminant, OMA.W3008.hh, map_ofNat]
      ring
    rw [this]
    refine mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) ?_
    intro h
    have := congrArg PowerSeries.constantCoeff h
    simp at this
  · rfl
  · rw [OMA.W3008.defect_hh]
    exact OMA.W3008.defect_gg
