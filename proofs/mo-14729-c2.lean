import OMAStatements.S_mo_14729_c2
import Mathlib

namespace Stab14729
open OMA.S_mo_14729_c2 Matrix

section iso
variable {m : ℕ} (π : Fin (m + 1) → ℝ) (hπ : ∑ i, π i = 1)

/-- the functional `v ↦ π v` -/
def phi : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := π ⬝ᵥ v
  map_add' := dotProduct_add π
  map_smul' c v := by simp

lemma phi_one (hπ : ∑ i, π i = 1) : phi π 1 = 1 := by
  change π ⬝ᵥ 1 = 1
  rw [dotProduct_one, hπ]

/-- projection to the kernel along the constant vectors -/
def pr : (Fin (m + 1) → ℝ) →ₗ[ℝ] LinearMap.ker (phi π) :=
  LinearMap.codRestrict _ (LinearMap.id - (phi π).smulRight (1 : Fin (m + 1) → ℝ)) (fun v => by
    rw [LinearMap.mem_ker]
    simp [phi_one π hπ])

lemma pr_coe (v : Fin (m + 1) → ℝ) : (pr π hπ v : Fin (m + 1) → ℝ) = v - phi π v • 1 := rfl

lemma pr_ker (x : LinearMap.ker (phi π)) : pr π hπ x = x := by
  apply Subtype.ext
  rw [pr_coe, LinearMap.mem_ker.mp x.2, zero_smul, sub_zero]

/-- extend an endomorphism of the kernel by the identity on constants -/
def ext : Module.End ℝ (LinearMap.ker (phi π)) →* Module.End ℝ (Fin (m + 1) → ℝ) where
  toFun T := (phi π).smulRight (1 : Fin (m + 1) → ℝ) +
    (LinearMap.ker (phi π)).subtype ∘ₗ T ∘ₗ pr π hπ
  map_one' := by
    apply LinearMap.ext
    intro v
    change phi π v • 1 + (pr π hπ v : Fin (m + 1) → ℝ) = v
    rw [pr_coe]; abel
  map_mul' S T := by
    apply LinearMap.ext
    intro v
    change phi π v • 1 + (S (T (pr π hπ v)) : Fin (m + 1) → ℝ) =
      phi π (phi π v • 1 + (T (pr π hπ v) : Fin (m + 1) → ℝ)) • 1 +
        (S (pr π hπ (phi π v • 1 + (T (pr π hπ v) : Fin (m + 1) → ℝ))) : Fin (m + 1) → ℝ)
    have h1 : pr π hπ (1 : Fin (m + 1) → ℝ) = 0 := by
      apply Subtype.ext
      rw [pr_coe, phi_one π hπ, one_smul, sub_self]; rfl
    rw [map_add, map_add, map_smul, map_smul, phi_one π hπ, h1, smul_zero, zero_add, pr_ker,
      LinearMap.mem_ker.mp (T (pr π hπ v)).2, smul_eq_mul, mul_one, add_zero]

lemma ext_apply (T : Module.End ℝ (LinearMap.ker (phi π))) (v : Fin (m + 1) → ℝ) :
    ext π hπ T v = phi π v • 1 + (T (pr π hπ v) : Fin (m + 1) → ℝ) := rfl

def g : LinearMap.GeneralLinearGroup ℝ (LinearMap.ker (phi π)) →* GL (Fin (m + 1)) ℝ :=
  (GeneralLinearGroup.toLin (n := Fin (m + 1)) (R := ℝ)).symm.toMonoidHom.comp (Units.map (ext π hπ))

lemma g_apply (T : LinearMap.GeneralLinearGroup ℝ (LinearMap.ker (phi π))) (v : Fin (m + 1) → ℝ) :
    (g π hπ T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v = ext π hπ T.1 v := by
  change (LinearMap.toMatrix' (ext π hπ T.1)) *ᵥ v = _
  rw [LinearMap.toMatrix'_mulVec]

lemma g_inj : Function.Injective (g π hπ) := by
  intro S T h
  apply Units.ext
  apply LinearMap.ext
  intro x
  have h1 := g_apply π hπ S x
  rw [h, g_apply, ext_apply, ext_apply, pr_ker] at h1
  exact (Subtype.ext (add_left_cancel h1)).symm

lemma mem_stab {R : GL (Fin (m + 1)) ℝ} : R ∈ stab π ↔
    (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ 1 = 1 ∧ π ᵥ* (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = π := Iff.rfl

lemma phi_stab {R : GL (Fin (m + 1)) ℝ} (h : R ∈ stab π) (v : Fin (m + 1) → ℝ) :
    phi π ((R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ v) = phi π v := by
  change π ⬝ᵥ _ = π ⬝ᵥ v
  rw [dotProduct_mulVec, h.2]

/-- restriction of an element of the group to the kernel -/
def res {R : GL (Fin (m + 1)) ℝ} (h : R ∈ stab π) : Module.End ℝ (LinearMap.ker (phi π)) :=
  (Matrix.mulVecLin (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).restrict (fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [mulVecLin_apply, phi_stab π h, hv])

lemma res_coe {R : GL (Fin (m + 1)) ℝ} (h : R ∈ stab π) (x : LinearMap.ker (phi π)) :
    (res π h x : Fin (m + 1) → ℝ) = (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (x : Fin (m + 1) → ℝ) := rfl

lemma g_range : (g π hπ).range = stab π := by
  ext R
  constructor
  · rintro ⟨T, rfl⟩
    rw [mem_stab]
    constructor
    · rw [g_apply, ext_apply, phi_one π hπ]
      have h1 : pr π hπ (1 : Fin (m + 1) → ℝ) = 0 := by
        apply Subtype.ext
        rw [pr_coe, phi_one π hπ, one_smul, sub_self]; rfl
      rw [h1, map_zero]; simp
    · apply dotProduct_eq
      intro v
      rw [← dotProduct_mulVec, g_apply, ext_apply]
      change phi π _ = phi π v
      rw [map_add, map_smul, phi_one π hπ, LinearMap.mem_ker.mp (T.1 (pr π hπ v)).2]
      simp
  · intro h
    have h' := (stab π).inv_mem h
    refine ⟨⟨res π h, res π h', ?_, ?_⟩, ?_⟩
    · apply LinearMap.ext; intro x; apply Subtype.ext
      change (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ ((R⁻¹ : GL (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (x : Fin (m + 1) → ℝ) = x
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    · apply LinearMap.ext; intro x; apply Subtype.ext
      change ((R⁻¹ : GL (Fin (m + 1)) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ (x : Fin (m + 1) → ℝ) = x
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    · apply Units.ext
      apply Matrix.mulVec_injective
      funext v
      rw [g_apply, ext_apply]
      change phi π v • 1 + (res π h (pr π hπ v) : Fin (m + 1) → ℝ) = _
      rw [res_coe, pr_coe, mulVec_sub, mulVec_smul, h.1]; abel

include hπ in
lemma finrank_ker : Module.finrank ℝ (LinearMap.ker (phi π)) = m := by
  have h := LinearMap.finrank_range_add_finrank_ker (phi π)
  have hs : LinearMap.range (phi π) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨c • 1, by rw [map_smul, phi_one π hπ, smul_eq_mul, mul_one]⟩
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
  omega

include hπ in
lemma iso : Nonempty (stab π ≃* GL (Fin m) ℝ) := by
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (phi π)) (finrank_ker π hπ)
  exact ⟨(MulEquiv.subgroupCongr (g_range π hπ)).symm.trans
    ((MonoidHom.ofInjective (g_inj π hπ)).symm.trans (GeneralLinearGroup.toLin' b).symm)⟩

end iso

section bayes
variable {n : ℕ} (π : Fin n → ℝ)

noncomputable def bay (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => π j * R j i / π i

lemma bay_mul (h : ∀ i, π i ≠ 0) (R S : Matrix (Fin n) (Fin n) ℝ) :
    bay π (R * S) = bay π S * bay π R := by
  funext i j
  rw [Matrix.mul_apply]
  change π j * (R * S) j i / π i = ∑ k, π k * S k i / π i * (π j * R j k / π k)
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := h k
  have := h i
  field_simp

lemma bay_one (h : ∀ i, π i ≠ 0) : bay π 1 = 1 := by
  funext i j
  change π j * (1 : Matrix (Fin n) (Fin n) ℝ) j i / π i = _
  by_cases hij : i = j
  · subst hij; simp [h i]
  · rw [one_apply_ne hij, one_apply_ne (Ne.symm hij)]; simp

lemma bay_bay (h : ∀ i, π i ≠ 0) (R : Matrix (Fin n) (Fin n) ℝ) : bay π (bay π R) = R := by
  funext i j
  change π j * (π i * R i j / π j) / π i = _
  have := h i
  have := h j
  field_simp

noncomputable def bayU (h : ∀ i, π i ≠ 0) (R : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  ⟨bay π R, bay π (R⁻¹ : GL (Fin n) ℝ),
    by rw [← bay_mul π h, ← Units.val_mul, inv_mul_cancel, Units.val_one, bay_one π h],
    by rw [← bay_mul π h, ← Units.val_mul, mul_inv_cancel, Units.val_one, bay_one π h]⟩

lemma bay_mem (h : ∀ i, π i ≠ 0) {R : GL (Fin n) ℝ} (hR : R ∈ stab π) : bayU π h R ∈ stab π := by
  constructor
  · funext i
    change ∑ j, π j * R.1 j i / π i * 1 = 1
    have h3 : ∑ j, π j * R.1 j i = π i := congrFun hR.2 i
    simp only [mul_one]
    rw [← Finset.sum_div, h3, div_self (h i)]
  · funext j
    have h1 : ∑ i, R.1 j i * 1 = 1 := congrFun hR.1 j
    change ∑ i, π i * (π j * R.1 j i / π i) = π j
    calc _ = ∑ i, π j * (R.1 j i * 1) := Finset.sum_congr rfl fun i _ => by
          have := h i
          field_simp
      _ = π j := by rw [← Finset.mul_sum, h1, mul_one]

lemma bayes (h : ∀ i, π i ≠ 0) : ∃ β : stab π → stab π,
      (∀ (R : stab π) (i j : Fin n), (β R).1 i j = π j * R.1 j i / π i) ∧
      (∀ R S : stab π, β (R * S) = β S * β R) ∧ ∀ R : stab π, β (β R) = R :=
  ⟨fun R => ⟨bayU π h R.1, bay_mem π h R.2⟩, fun _ _ _ => rfl,
    fun R S => Subtype.ext (Units.ext (bay_mul π h R.1.1 S.1.1)),
    fun R => Subtype.ext (Units.ext (bay_bay π h R.1.1))⟩

end bayes

end Stab14729

theorem OMA.solution : type_of% @OMA.S_mo_14729_c2.main :=
  fun _ π hπ => ⟨Stab14729.iso π hπ, fun h => Stab14729.bayes π h⟩
