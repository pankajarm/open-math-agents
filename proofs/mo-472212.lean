import OMAStatements.S_mo_472212
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_472212

section
variable {G : Type} [Group G] (H : Subgroup G)

/-- right multiplication by `n⁻¹` on `G ⧸ H`, for `n` normalizing `H`. -/
def x213w8_sf (n : Subgroup.normalizer (H : Set G)) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun g => g * (n : G)⁻¹) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hn := (Subgroup.mem_normalizer_iff.1 n.2) (a⁻¹ * b)
    have := hn.1 hab
    simpa [mul_assoc] using this)

theorem x213w8_sf_mk (n : Subgroup.normalizer (H : Set G)) (g : G) :
    x213w8_sf H n (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := rfl

def x213w8_perm (n : Subgroup.normalizer (H : Set G)) : Equiv.Perm (G ⧸ H) where
  toFun := x213w8_sf H n
  invFun := x213w8_sf H n⁻¹
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => rw [x213w8_sf_mk, x213w8_sf_mk]; simp
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g => rw [x213w8_sf_mk, x213w8_sf_mk]; simp

theorem x213w8_perm_mk (n : Subgroup.normalizer (H : Set G)) (g : G) :
    x213w8_perm H n (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := rfl

theorem x213w8_perm_mem (n : Subgroup.normalizer (H : Set G)) :
    x213w8_perm H n ∈ equivAut G H := by
  intro g q
  induction q using QuotientGroup.induction_on with
  | H a =>
    change x213w8_perm H n ((g * a : G) : G ⧸ H) = g • x213w8_perm H n (a : G ⧸ H)
    rw [x213w8_perm_mk, x213w8_perm_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]

def x213w8_hom : Subgroup.normalizer (H : Set G) →* equivAut G H where
  toFun n := ⟨x213w8_perm H n, x213w8_perm_mem H n⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => change x213w8_perm H 1 (a : G ⧸ H) = (a : G ⧸ H); rw [x213w8_perm_mk]; simp
  map_mul' n m := by
    apply Subtype.ext
    apply Equiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      change x213w8_perm H (n * m) (a : G ⧸ H) = x213w8_perm H n (x213w8_perm H m (a : G ⧸ H))
      rw [x213w8_perm_mk, x213w8_perm_mk, x213w8_perm_mk]
      simp [mul_assoc]

theorem x213w8_ker : (x213w8_hom H).ker = H.subgroupOf (Subgroup.normalizer (H : Set G)) := by
  ext n
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have h2 := congrArg (fun σ : equivAut G H => (σ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H)) h
    change x213w8_perm H n ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h2
    rw [x213w8_perm_mk, QuotientGroup.eq] at h2
    simpa using h2
  · intro h
    apply Subtype.ext
    apply Equiv.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      change x213w8_perm H n (a : G ⧸ H) = (a : G ⧸ H)
      rw [x213w8_perm_mk, QuotientGroup.eq]
      simpa [mul_assoc] using h

theorem x213w8_surj : Function.Surjective (x213w8_hom H) := by
  intro σ
  obtain ⟨m, hm⟩ := QuotientGroup.mk_surjective ((σ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H))
  have hσ : ∀ g : G, (σ : Equiv.Perm (G ⧸ H)) (g : G ⧸ H) = ((g * m : G) : G ⧸ H) := by
    intro g
    have := σ.2 g ((1 : G) : G ⧸ H)
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this
    rw [this, ← hm, MulAction.Quotient.smul_mk, smul_eq_mul]
  have hnorm : m⁻¹ ∈ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [inv_inv]
    constructor
    · intro hh
      have e1 : ((1 : G) : G ⧸ H) = ((h : G) : G ⧸ H) := by
        rw [QuotientGroup.eq]; simpa using hh
      have e2 := congrArg (σ : Equiv.Perm (G ⧸ H)) e1
      rw [hσ, hσ, QuotientGroup.eq] at e2
      simpa [mul_assoc] using e2
    · intro hh
      have e2 : (σ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H) =
          (σ : Equiv.Perm (G ⧸ H)) ((h : G) : G ⧸ H) := by
        rw [hσ, hσ, QuotientGroup.eq]
        simpa [mul_assoc] using hh
      have e1 := (σ : Equiv.Perm (G ⧸ H)).injective e2
      rw [QuotientGroup.eq] at e1
      simpa using e1
  refine ⟨⟨m⁻¹, hnorm⟩, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H a =>
    change x213w8_perm H ⟨m⁻¹, hnorm⟩ (a : G ⧸ H) = (σ : Equiv.Perm (G ⧸ H)) (a : G ⧸ H)
    rw [x213w8_perm_mk, hσ]
    simp

end

theorem x213w8_iso (G : Type) [Group G] (H : Subgroup G) :
    haveI : (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal :=
        Subgroup.normal_in_normalizer
    Nonempty (equivAut G H ≃*
        (Subgroup.normalizer (H : Set G) ⧸ H.subgroupOf (Subgroup.normalizer (H : Set G)))) := by
  exact ⟨((QuotientGroup.quotientMulEquivOfEq (x213w8_ker H)).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (x213w8_surj H))).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_472212.main := fun G _ H => x213w8_iso G H
