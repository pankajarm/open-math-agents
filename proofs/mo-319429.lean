import OMAStatements.S_mo_319429

namespace MO319429Proof

open OMA.S_mo_319429
open scoped TensorProduct

/-! ### Contraction Map `b₁ ⊗ (b₂ ⊗ t) ↦ (b₁ * b₂) ⊗ t` -/

private noncomputable def mulContract (A B T : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup T] [Module A T] :
    B ⊗[A] (B ⊗[A] T) →ₗ[A] B ⊗[A] T :=
  TensorProduct.lift
    { toFun := fun b₁ =>
        TensorProduct.lift
          { toFun := fun b₂ => TensorProduct.mk A B T (b₁ * b₂)
            map_add' := fun b₂ b₂' => by
              ext t
              simp [mul_add, TensorProduct.add_tmul]
            map_smul' := fun a b₂ => by
              ext t
              simp [mul_smul_comm, TensorProduct.smul_tmul'] }
      map_add' := fun b₁ b₁' => by
        ext b₂ t
        simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun a b₁ => by
        ext b₂ t
        simp [smul_mul_assoc, TensorProduct.smul_tmul'] }

private lemma mulContract_tmul (A B T : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup T] [Module A T] (b₁ b₂ : B) (t : T) :
    mulContract A B T (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] t)) = (b₁ * b₂) ⊗ₜ[A] t := by
  simp [mulContract]

private noncomputable def amitsurContract (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) :
    B ⊗[A] amitsurObj A B M (n + 1) →ₗ[A] B ⊗[A] amitsurObj A B M n :=
  mulContract A B (amitsurObj A B M n)

private lemma amitsurContract_tmul (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) (b₁ b₂ : B) (t : amitsurObj A B M n) :
    amitsurContract A B M n (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] t : amitsurObj A B M (n + 1))) =
      (b₁ * b₂) ⊗ₜ[A] t :=
  mulContract_tmul A B (amitsurObj A B M n) b₁ b₂ t

/-! ### `d^{n+1} ∘ d^n = 0` -/

private lemma amitsurDiff_comp_eq_zero (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    ∀ n : ℕ, (amitsurDiff A B M (n + 1)).comp (amitsurDiff A B M n) = 0
  | 0 => by
    ext m
    change ((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m) - (1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] m)) = 0
    exact sub_self _
  | n + 1 => by
    have ih := amitsurDiff_comp_eq_zero A B M n
    apply TensorProduct.ext'
    intro b w
    change (amitsurDiff A B M (n + 2))
      (((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] w) : amitsurObj A B M (n + 2)) -
        (b ⊗ₜ[A] (amitsurDiff A B M n w) : amitsurObj A B M (n + 2))) = 0
    erw [map_sub]
    change (((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] w) : amitsurObj A B M (n + 2)) : amitsurObj A B M (n + 3)) -
        ((1 : B) ⊗ₜ[A] (amitsurDiff A B M (n + 1) (b ⊗ₜ[A] w)) : amitsurObj A B M (n + 3))) -
      (((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] (amitsurDiff A B M n w) : amitsurObj A B M (n + 2)) : amitsurObj A B M (n + 3)) -
        (b ⊗ₜ[A] (amitsurDiff A B M (n + 1) (amitsurDiff A B M n w)) : amitsurObj A B M (n + 3))) = 0
    have hzero : amitsurDiff A B M (n + 1) (amitsurDiff A B M n w) = 0 := by
      have := LinearMap.congr_fun ih w
      simpa using this
    erw [hzero, TensorProduct.tmul_zero, sub_zero]
    change (((1 : B) ⊗ₜ[A] ((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] w) : amitsurObj A B M (n + 2)) : amitsurObj A B M (n + 3)) -
        ((1 : B) ⊗ₜ[A] (((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] w) : amitsurObj A B M (n + 2)) -
          (b ⊗ₜ[A] (amitsurDiff A B M n w) : amitsurObj A B M (n + 2))) : amitsurObj A B M (n + 3))) -
      ((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] (amitsurDiff A B M n w) : amitsurObj A B M (n + 2)) : amitsurObj A B M (n + 3)) = 0
    erw [TensorProduct.tmul_sub]
    abel

/-! ### Contracting Homotopy after Tensoring with `B` -/

private lemma lTensor_diff0_retract (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (x : B ⊗[A] amitsurObj A B M 0) :
    amitsurContract A B M 0 (LinearMap.lTensor B (amitsurDiff A B M 0) x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    exact (amitsurContract_tmul A B M 0 b 1 m).trans (by rw [mul_one])
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]

private lemma lTensor_homotopy (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] (n : ℕ) (x : B ⊗[A] amitsurObj A B M (n + 1)) :
    amitsurContract A B M (n + 1)
        (LinearMap.lTensor B (amitsurDiff A B M (n + 1)) x) +
      LinearMap.lTensor B (amitsurDiff A B M n)
        (amitsurContract A B M n x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b₁ w =>
    induction w using TensorProduct.induction_on with
    | zero =>
      change amitsurContract A B M (n + 1)
          (LinearMap.lTensor B (amitsurDiff A B M (n + 1)) (b₁ ⊗ₜ[A] (0 : amitsurObj A B M (n + 1)))) +
        LinearMap.lTensor B (amitsurDiff A B M n)
          (amitsurContract A B M n (b₁ ⊗ₜ[A] (0 : amitsurObj A B M (n + 1)))) =
        b₁ ⊗ₜ[A] (0 : amitsurObj A B M (n + 1))
      simp
    | tmul b₂ t =>
      change amitsurContract A B M (n + 1)
          (b₁ ⊗ₜ[A] (((1 : B) ⊗ₜ[A] (b₂ ⊗ₜ[A] t : amitsurObj A B M (n + 1)) : amitsurObj A B M (n + 2)) -
            (b₂ ⊗ₜ[A] (amitsurDiff A B M n t) : amitsurObj A B M (n + 2)))) +
        (LinearMap.lTensor B (amitsurDiff A B M n))
          (amitsurContract A B M n (b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] t : amitsurObj A B M (n + 1)))) =
        b₁ ⊗ₜ[A] (b₂ ⊗ₜ[A] t : amitsurObj A B M (n + 1))
      erw [TensorProduct.tmul_sub, map_sub, amitsurContract_tmul, amitsurContract_tmul, mul_one]
      exact sub_add_cancel _ _
    | add u v hu hv =>
      let u' : amitsurObj A B M (n + 1) := u
      let v' : amitsurObj A B M (n + 1) := v
      change amitsurContract A B M (n + 1)
          (LinearMap.lTensor B (amitsurDiff A B M (n + 1)) (b₁ ⊗ₜ[A] (u' + v'))) +
        LinearMap.lTensor B (amitsurDiff A B M n)
          (amitsurContract A B M n (b₁ ⊗ₜ[A] (u' + v'))) =
        b₁ ⊗ₜ[A] (u' + v')
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, add_add_add_comm]
      exact congrArg₂ (· + ·) hu hv
  | add u v hu hv =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hu, hv]

/-! ### Exactness of the Amitsur Complex for Faithfully Flat `A → B` -/

private lemma amitsur_injective_and_exact (A B M : Type 0) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [AddCommGroup M] [Module A M] :
    Function.Injective (amitsurDiff A B M 0) ∧
    ∀ n : ℕ, Function.Exact (amitsurDiff A B M n) (amitsurDiff A B M (n + 1)) := by
  constructor
  · rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective (R := A) (M := B)]
    intro x y hxy
    have h := congrArg (amitsurContract A B M 0) hxy
    rw [lTensor_diff0_retract A B M x, lTensor_diff0_retract A B M y] at h
    exact h
  · intro n
    rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact (R := A) (M := B)]
    intro x
    constructor
    · intro hx
      refine ⟨amitsurContract A B M n x, ?_⟩
      have h := lTensor_homotopy A B M n x
      rw [hx, map_zero, zero_add] at h
      exact h
    · rintro ⟨y, rfl⟩
      have h := LinearMap.congr_fun (amitsurDiff_comp_eq_zero A B M n)
      have hcomp : (LinearMap.lTensor B (amitsurDiff A B M (n + 1))).comp
          (LinearMap.lTensor B (amitsurDiff A B M n)) = 0 := by
        rw [← LinearMap.lTensor_comp, amitsurDiff_comp_eq_zero A B M n, LinearMap.lTensor_zero]
      have := LinearMap.congr_fun hcomp y
      simpa using this

end MO319429Proof

theorem OMA.solution : type_of% @OMA.S_mo_319429.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B M _ _ _ _ _ _
    exact MO319429Proof.amitsur_injective_and_exact A B M
  · intro A B M _ _ _ _ _ _
    obtain ⟨hinj, hex⟩ := MO319429Proof.amitsur_injective_and_exact A B M
    constructor
    · have hker : LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B M 1) =
          LinearMap.range (OMA.S_mo_319429.amitsurDiff A B M 0) :=
        LinearMap.exact_iff.mp (hex 0)
      exact ⟨(LinearEquiv.ofEq _ _ hker).trans
        (LinearEquiv.ofInjective (OMA.S_mo_319429.amitsurDiff A B M 0) hinj).symm⟩
    · intro n
      exact LinearMap.exact_iff.mp (hex (n + 1))
  · intro A B₁ B₂ M _ _ _ _ _ _ _ _ _
    obtain ⟨hinj₁, hex₁⟩ := MO319429Proof.amitsur_injective_and_exact A B₁ M
    obtain ⟨hinj₂, hex₂⟩ := MO319429Proof.amitsur_injective_and_exact A B₂ M
    constructor
    · have hker₁ : LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₁ M 1) =
          LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₁ M 0) :=
        LinearMap.exact_iff.mp (hex₁ 0)
      have hker₂ : LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₂ M 1) =
          LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₂ M 0) :=
        LinearMap.exact_iff.mp (hex₂ 0)
      let e₁ := (LinearEquiv.ofEq _ _ hker₁).trans
        (LinearEquiv.ofInjective (OMA.S_mo_319429.amitsurDiff A B₁ M 0) hinj₁).symm
      let e₂ := (LinearEquiv.ofEq _ _ hker₂).trans
        (LinearEquiv.ofInjective (OMA.S_mo_319429.amitsurDiff A B₂ M 0) hinj₂).symm
      exact ⟨e₁.trans e₂.symm⟩
    · intro n
      have h₁ : (LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₁ M (n + 1))).comap
          (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₁ M (n + 2))).subtype = ⊤ := by
        rw [Submodule.comap_subtype_eq_top, ← LinearMap.exact_iff.mp (hex₁ (n + 1))]
      have h₂ : (LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₂ M (n + 1))).comap
          (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₂ M (n + 2))).subtype = ⊤ := by
        rw [Submodule.comap_subtype_eq_top, ← LinearMap.exact_iff.mp (hex₂ (n + 1))]
      haveI : Subsingleton (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₁ M (n + 2)) ⧸
          (LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₁ M (n + 1))).comap
            (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₁ M (n + 2))).subtype) := by
        rw [h₁]; infer_instance
      haveI : Subsingleton (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₂ M (n + 2)) ⧸
          (LinearMap.range (OMA.S_mo_319429.amitsurDiff A B₂ M (n + 1))).comap
            (LinearMap.ker (OMA.S_mo_319429.amitsurDiff A B₂ M (n + 2))).subtype) := by
        rw [h₂]; infer_instance
      exact ⟨{
        toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_smul' := fun _ _ => Subsingleton.elim _ _
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
      }⟩
