import OMAStatements.S_mo_261893_c2
import Mathlib

namespace P261893

open TensorProduct OMA.S_mo_261893_c2

variable {k L : Type} [Field k] [LieRing L] [LieAlgebra k L] {A : Type} [CommRing A] [Algebra k A]

lemma ad_pow (l : ℕ) (h : LieModule.lowerCentralSeries k L L l = ⊥) (X : A ⊗[k] L) :
    (LieAlgebra.ad A (A ⊗[k] L) X) ^ l = 0 := by
  have h2 : LieModule.lowerCentralSeries A (A ⊗[k] L) (A ⊗[k] L) l = ⊥ := by
    rw [LieSubmodule.lowerCentralSeries_tensor_eq_baseChange, h, LieSubmodule.baseChange_bot]
  refine LinearMap.ext fun Y => ?_
  have := LieModule.iterate_toEnd_mem_lowerCentralSeries A (A ⊗[k] L) (A ⊗[k] L) X Y l
  rw [h2, LieSubmodule.mem_bot] at this
  rw [Module.End.pow_apply]
  exact this

lemma key {M : Type} [AddCommGroup M] [Module A M] (l p : ℕ) [CharP k p] (hp : p.Prime) (hl : l < p)
    (D : Module.End A M) (hD : D ^ l = 0) (φ : M →ₗ[A] A) :
    φ ∘ₗ (∑ i ∈ Finset.range l, algebraMap k A ((i.factorial : k)⁻¹) • D ^ i) = φ ↔ φ ∘ₗ D = 0 := by
  have hf : ∀ i, i ≤ l → (i.factorial : k) ≠ 0 := by
    intro i hi h0
    rw [CharP.cast_eq_zero_iff k p, hp.dvd_factorial] at h0
    omega
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · have h1 : ∀ x : M, x = 0 := fun x => by
      have := LinearMap.congr_fun hD x
      simpa using this
    constructor <;> intro _ <;> ext x <;> simp [h1 x]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  set u : Module.End A M := ∑ i ∈ Finset.range (m + 1), algebraMap k A (((i + 1).factorial : k)⁻¹) • D ^ i with hu
  have hDu : (∑ i ∈ Finset.range (m + 1), algebraMap k A ((i.factorial : k)⁻¹) • D ^ i) = 1 + D * u := by
    rw [hu, Finset.sum_range_succ', Finset.sum_range_succ, mul_add, Finset.mul_sum]
    simp only [mul_smul_comm, ← pow_succ', hD, smul_zero, add_zero]
    simp [add_comm]
  have hc : Commute D u := by
    rw [hu]
    refine Commute.sum_right _ _ _ fun i _ => ?_
    exact ((Commute.refl D).pow_right i).smul_right _
  have hunit : IsUnit u := by
    have h1 : u = 1 + D * ∑ i ∈ Finset.range m, algebraMap k A (((i + 2).factorial : k)⁻¹) • D ^ i := by
      rw [hu, Finset.sum_range_succ', Finset.mul_sum]
      simp only [mul_smul_comm, ← pow_succ']
      rw [add_comm]
      simp
    rw [h1]
    refine IsNilpotent.isUnit_one_add ?_
    refine Commute.isNilpotent_mul_right ?_ ⟨m + 1, hD⟩
    refine Commute.sum_right _ _ _ fun i _ => ?_
    exact ((Commute.refl D).pow_right i).smul_right _
  rw [hDu]
  obtain ⟨v, hv⟩ := hunit
  have e1 : φ ∘ₗ (1 + D * u) = φ + (φ ∘ₗ D) ∘ₗ u := by
    ext x; simp
  rw [e1]
  constructor
  · intro h
    have h2 : (φ ∘ₗ D) ∘ₗ u = 0 := by simpa using h
    have h3 : ((φ ∘ₗ D) ∘ₗ u) ∘ₗ ((v⁻¹ : (Module.End A M)ˣ) : Module.End A M) = φ ∘ₗ D := by
      rw [LinearMap.comp_assoc, ← hv]
      have : (v : Module.End A M) ∘ₗ ((v⁻¹ : (Module.End A M)ˣ) : Module.End A M) = LinearMap.id := v.mul_inv
      rw [this, LinearMap.comp_id]
    rw [← h3, h2, LinearMap.zero_comp]
  · intro h
    rw [h]; simp

lemma ext_tmul (f : L →ₗ[k] k) (a : A) (x : L) : formExt A f (a ⊗ₜ x) = f x • a := by
  simp [formExt]

lemma ker_eq [FiniteDimensional k L] (f : L →ₗ[k] k) (X : A ⊗[k] L) (h : ∀ Y, formExt A f ⁅X, Y⁆ = 0) :
    X ∈ Set.range ((rad f).subtype.baseChange A) := by
  let b := Module.finBasis k L
  let ψ : L →ₗ[k] (Fin (Module.finrank k L) → k) := LinearMap.pi fun j => -(f ∘ₗ (LieAlgebra.ad k L (b j)))
  have hψa : ∀ x j, ψ x j = f ⁅x, b j⁆ := fun x j => by
    change -(f ⁅b j, x⁆) = _
    rw [← map_neg, lie_skew]
  have hψ : LinearMap.ker ψ = rad f := by
    ext x
    constructor
    · intro hx Y
      have h2 : f ∘ₗ (LieAlgebra.ad k L x : L →ₗ[k] L) = 0 := by
        refine b.ext fun j => ?_
        exact (hψa x j).symm.trans (congrFun hx j)
      exact LinearMap.congr_fun h2 Y
    · intro hx
      ext j
      exact (hψa x j).trans (hx (b j))
  have hX : X ∈ LinearMap.ker (ψ.lTensor A) := by
    rw [LinearMap.mem_ker]
    apply (TensorProduct.piScalarRight k A A (Fin (Module.finrank k L))).injective
    rw [map_zero]
    ext j
    have h1 := h (1 ⊗ₜ b j)
    rw [Pi.zero_apply, ← h1]
    clear h h1
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, add_lie, map_add]
    | tmul a x =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, ext_tmul, mul_one]
      simp [hψa]
  have hX2 : X ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A A ψ) := hX
  rw [Module.Flat.ker_lTensor_eq, hψ] at hX2
  obtain ⟨z, hz⟩ := hX2
  exact ⟨z, hz⟩

end P261893

open TensorProduct OMA.S_mo_261893_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_261893_c2.main := by
  intro k L _ _ _ _ p l _ hp hl hnil f A _ _
  have h1 : ∀ X : A ⊗[k] L, coAd k A l X (formExt A f) = formExt A f ↔ ∀ Y, formExt A f ⁅X, Y⁆ = 0 := by
    intro X
    unfold coAd Ad
    rw [P261893.key l p hp hl _ (P261893.ad_pow l hnil (-X))]
    constructor
    · intro h Y
      have := LinearMap.congr_fun h Y
      simpa using this
    · intro h
      refine LinearMap.ext fun Y => ?_
      simp [h Y]
  refine ⟨h1, ?_⟩
  apply Set.Subset.antisymm
  · intro X hX
    exact P261893.ker_eq f X ((h1 X).1 hX)
  · rintro _ ⟨z, rfl⟩
    change coAd k A l _ (formExt A f) = formExt A f
    rw [h1]
    intro Y
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, add_lie, map_add, hx, hy, add_zero]
    | tmul a x =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => rw [lie_add, map_add, hu, hv, add_zero]
      | tmul c y =>
        rw [LinearMap.baseChange_tmul, LieAlgebra.ExtendScalars.bracket_tmul, P261893.ext_tmul]
        have := x.2 y
        simp [this]
