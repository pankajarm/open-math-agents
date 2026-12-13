import OMAStatements.S_mo_424624
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_424624

variable {N A : Type} [Group N] [CommGroup A] (T : Subgroup N) [hN : T.Normal]

def conjT (x : N) : T →* T where
  toFun t := ⟨x⁻¹ * t.1 * x, by simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

theorem conjT_eq (hc : ∀ a b : T, a * b = b * a) (x y : N) (h : x⁻¹ * y ∈ T) (t : T) :
    conjT T y t = conjT T x t := by
  set s : T := ⟨x⁻¹ * y, h⟩
  have hy : y = x * s.1 := by simp [s]
  have key : s * conjT T y t = conjT T x t * s := by
    apply Subtype.ext
    simp only [conjT, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, s]
    group
  have := hc s (conjT T y t)
  rw [this] at key
  exact mul_right_cancel key

def act (hc : ∀ a b : T, a * b = b * a) (q : N ⧸ T) (ξ : T →* A) : T →* A :=
  Quotient.liftOn' q (fun x => ξ.comp (conjT T x)) (by
    intro x y hxy
    have h : x⁻¹ * y ∈ T := QuotientGroup.leftRel_apply.mp hxy
    ext t
    simp only [MonoidHom.comp_apply]
    rw [conjT_eq T hc x y h t])

def mact (hc : ∀ a b : T, a * b = b * a) : MulAction (N ⧸ T) (T →* A) where
  smul q ξ := act T hc q ξ
  one_smul ξ := by
    ext t
    show ξ (conjT T 1 t) = ξ t
    congr 1
    ext; simp [conjT]
  mul_smul p q ξ := by
    induction p using QuotientGroup.induction_on with
    | H x =>
    induction q using QuotientGroup.induction_on with
    | H y =>
    ext t
    show ξ (conjT T (x * y) t) = ξ (conjT T y (conjT T x t))
    congr 1
    ext; simp [conjT, mul_assoc]

theorem res (hc : ∀ a b : T, a * b = b * a) :
    ∃ (_ : MulAction (N ⧸ T) (T →* A)),
        ∀ (x : N) (ξ : T →* A) (t : T),
          ((QuotientGroup.mk x : N ⧸ T) • ξ) t =
            ξ ⟨x⁻¹ * t.1 * x, by simpa only [inv_inv] using hN.conj_mem t.1 t.2 x⁻¹⟩ :=
  ⟨mact T hc, fun _ _ _ => rfl⟩

end OMA.X216w2_424624

theorem OMA.solution : type_of% @OMA.S_mo_424624.main :=
  fun _ _ _ _ T _ hc => OMA.X216w2_424624.res T hc
