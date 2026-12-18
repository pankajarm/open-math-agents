import OMAStatements.S_mo_130337

open scoped TensorProduct

namespace OMA.S_mo_130337_Proof

open OMA.S_mo_130337

section Part1

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma parityAut_ι (m : M) :
    parityAut R M (ExteriorAlgebra.ι R m) = -ExteriorAlgebra.ι R m := by
  simp [parityAut]

private lemma parityAut_invol (a : ExteriorAlgebra R M) :
    parityAut R M (parityAut R M a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [parityAut_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma parityAut_mul_ι (a : ExteriorAlgebra R M) (m : M) :
    parityAut R M a * ExteriorAlgebra.ι R m = ExteriorAlgebra.ι R m * a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.commutes]
  | ι m' =>
    rw [parityAut_ι, neg_mul]
    have hsq : ExteriorAlgebra.ι R (m' + m) * ExteriorAlgebra.ι R (m' + m) = 0 :=
      ExteriorAlgebra.ι_sq_zero _
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
      ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
    exact neg_eq_of_add_eq_zero_right hsq
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb =>
    rw [map_add, add_mul, ha, hb, mul_add]

private lemma koszulDiff_algebraMap (φ : M →ₗ[R] R) (r : R) :
    koszulDiff φ (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  change (koszulAction φ (algebraMap R (ExteriorAlgebra R M) r) (0, 1)).1 = 0
  rw [AlgHom.commutes]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma koszulDiff_ι (φ : M →ₗ[R] R) (m : M) :
    koszulDiff φ (ExteriorAlgebra.ι R m) = algebraMap R (ExteriorAlgebra R M) (φ m) := by
  change (koszulAction φ (ExteriorAlgebra.ι R m) (0, 1)).1 = _
  simp [koszulAction, Algebra.algebraMap_eq_smul_one]

private lemma koszulAction_apply (φ : M →ₗ[R] R) (a x y : ExteriorAlgebra R M) :
    koszulAction φ a (x, y) = (parityAut R M a * x + koszulDiff φ a * y, a * y) := by
  induction a using ExteriorAlgebra.induction generalizing x y with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, koszulDiff_algebraMap, zero_mul, add_zero]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  | ι m =>
    rw [parityAut_ι, koszulDiff_ι]
    ext <;> simp [koszulAction, Algebra.smul_def]
  | mul a b ha hb =>
    rw [map_mul, Module.End.mul_apply, hb, ha, map_mul]
    have hdiff : koszulDiff φ (a * b) =
        parityAut R M a * koszulDiff φ b + koszulDiff φ a * b := by
      change (koszulAction φ (a * b) (0, 1)).1 = _
      rw [map_mul, Module.End.mul_apply, hb, ha]
      simp
    rw [hdiff]
    ext
    · simp only [mul_add, add_mul, mul_assoc]
      abel
    · simp only [mul_assoc]
  | add a b ha hb =>
    rw [map_add, LinearMap.add_apply, ha, hb, map_add, map_add]
    ext
    · simp only [Prod.fst_add, add_mul]
      abel
    · simp only [Prod.snd_add, add_mul]

private lemma koszulDiff_mul (φ : M →ₗ[R] R) (a b : ExteriorAlgebra R M) :
    koszulDiff φ (a * b) = koszulDiff φ a * b + parityAut R M a * koszulDiff φ b := by
  change (koszulAction φ (a * b) (0, 1)).1 = _
  rw [map_mul, Module.End.mul_apply, koszulAction_apply, koszulAction_apply]
  simp [add_comm]

private lemma parityAut_koszulDiff (φ : M →ₗ[R] R) (a : ExteriorAlgebra R M) :
    parityAut R M (koszulDiff φ a) = -koszulDiff φ (parityAut R M a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [koszulDiff_algebraMap, map_zero, AlgHom.commutes, koszulDiff_algebraMap, neg_zero]
  | ι m =>
    rw [koszulDiff_ι, AlgHom.commutes, parityAut_ι, map_neg, koszulDiff_ι, neg_neg]
  | mul a b ha hb =>
    rw [koszulDiff_mul, map_add, map_mul, map_mul, ha, hb, parityAut_invol,
      map_mul, koszulDiff_mul, parityAut_invol, neg_add, neg_mul, mul_neg]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]

private lemma koszulDiff_comp_self (φ : M →ₗ[R] R) (a : ExteriorAlgebra R M) :
    koszulDiff φ (koszulDiff φ a) = 0 := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [koszulDiff_algebraMap, map_zero]
  | ι m =>
    rw [koszulDiff_ι, koszulDiff_algebraMap]
  | mul a b ha hb =>
    rw [koszulDiff_mul, map_add, koszulDiff_mul, koszulDiff_mul, ha, hb,
      zero_mul, zero_add, mul_zero, add_zero, parityAut_koszulDiff, neg_mul, neg_add_cancel]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, add_zero]

private lemma parityAut_extMap (f : M →ₗ[R] N) (a : ExteriorAlgebra R M) :
    parityAut R N (extMap f a) = extMap f (parityAut R M a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [extMap, parityAut_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma koszulDiff_extMap (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (f : M →ₗ[R] N)
    (h : ψ.comp f = φ) (a : ExteriorAlgebra R M) :
    koszulDiff ψ (extMap f a) = extMap f (koszulDiff φ a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, koszulDiff_algebraMap, koszulDiff_algebraMap, map_zero]
  | ι m =>
    have hfm : ψ (f m) = φ m := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun h m
    have he : extMap f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
      simp [extMap]
    rw [he, koszulDiff_ι, koszulDiff_ι, AlgHom.commutes, hfm]
  | mul a b ha hb =>
    rw [map_mul, koszulDiff_mul, koszulDiff_mul, map_add, map_mul, map_mul,
      ha, hb, parityAut_extMap]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

end Part1

section Part2

variable {R M N V W : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private lemma ktParity_tmul (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktParity R M V (s ⊗ₜ[R] x) = s ⊗ₜ[R] parityAut R M x := rfl

private lemma ktParity_mul (a b : KTAlg R M V) :
    ktParity R M V (a * b) = ktParity R M V a * ktParity R M V b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [add_mul, map_add, ha₁, ha₂]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ => simp [mul_add, map_add, hb₁, hb₂]
    | tmul s₂ x₂ =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, ktParity_tmul, map_mul]

private lemma ktParity_invol (a : KTAlg R M V) :
    ktParity R M V (ktParity R M V a) = a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]
  | tmul s x => simp [ktParity_tmul, parityAut_invol]

private noncomputable def tateLift (δ : V →ₗ[R] M) :
    SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
  SymmetricAlgebra.lift
    { toFun := fun v =>
        TrivSqZeroExt.inl (SymmetricAlgebra.ι R V v) +
        TrivSqZeroExt.inr ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v))
      map_add' := fun v₁ v₂ => by
        rw [map_add, map_add, map_add, TensorProduct.tmul_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add, add_add_add_comm]
      map_smul' := fun r v => by
        simp [map_smul, TensorProduct.tmul_smul, smul_add] }

private lemma tateDer_eq_snd (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V) :
    tateDer δ s = TrivSqZeroExt.snd (tateLift δ s) := rfl

private lemma tateLift_fst (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V) :
    TrivSqZeroExt.fst (tateLift δ s) = s := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    rfl
  | ι v =>
    dsimp only [tateLift]
    rw [SymmetricAlgebra.lift_ι_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  | mul s₁ s₂ h₁ h₂ =>
    rw [map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, TrivSqZeroExt.fst_add, h₁, h₂]

private lemma tateDer_one (δ : V →ₗ[R] M) :
    tateDer δ (1 : SymmetricAlgebra R V) = 0 := by
  rw [tateDer_eq_snd, map_one, TrivSqZeroExt.snd_one]

private lemma tateDer_ι (δ : V →ₗ[R] M) (v : V) :
    tateDer δ (SymmetricAlgebra.ι R V v) =
      (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v) := by
  rw [tateDer_eq_snd]
  simp [tateLift]

private lemma smul_ktAlg_eq_mul (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    s • a = (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [smul_add, mul_add, h₁, h₂]
  | tmul t x =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']

private lemma op_smul_ktAlg_eq_mul (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    MulOpposite.op s • a = a * (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
  rw [op_smul_eq_smul, smul_ktAlg_eq_mul]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂]
  | tmul t x =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

private lemma tateDer_mul (δ : V →ₗ[R] M) (s₁ s₂ : SymmetricAlgebra R V) :
    tateDer δ (s₁ * s₂) =
      (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ +
      tateDer δ s₁ * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
  rw [tateDer_eq_snd, map_mul, TrivSqZeroExt.snd_mul, tateLift_fst, tateLift_fst,
    smul_ktAlg_eq_mul, op_smul_ktAlg_eq_mul]
  rfl

private lemma tmul_one_comm (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a = a * (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂]
  | tmul t x =>
    simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm]

private lemma tateDer_comm_tmul (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V)
    (x : ExteriorAlgebra R M) :
    ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x) * tateDer δ s =
      tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    have h0 : tateDer δ (algebraMap R (SymmetricAlgebra R V) r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, tateDer_one, smul_zero]
    rw [h0, mul_zero, zero_mul]
  | ι v =>
    rw [tateDer_ι, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      parityAut_mul_ι]
  | mul s₁ s₂ h₁ h₂ =>
    rw [tateDer_mul, mul_add, add_mul]
    have hc1 : ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x) *
        ((s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂) =
        (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ *
        ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := by
      rw [← mul_assoc, ← tmul_one_comm s₁, mul_assoc, h₂, ← mul_assoc]
    have hc2 : ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x) *
        (tateDer δ s₁ * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M))) =
        tateDer δ s₁ * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) *
        ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := by
      rw [← mul_assoc, h₁, mul_assoc, ← tmul_one_comm s₂, ← mul_assoc]
    rw [hc1, hc2]
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, mul_add, add_mul, h₁, h₂]

private lemma ktParity_tateDer (δ : V →ₗ[R] M) (s : SymmetricAlgebra R V) :
    ktParity R M V (tateDer δ s) = -tateDer δ s := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    have h0 : tateDer δ (algebraMap R (SymmetricAlgebra R V) r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, tateDer_one, smul_zero]
    rw [h0, map_zero, neg_zero]
  | ι v =>
    rw [tateDer_ι, ktParity_tmul, parityAut_ι, TensorProduct.tmul_neg]
  | mul s₁ s₂ h₁ h₂ =>
    rw [tateDer_mul, map_add, ktParity_mul, ktParity_mul, h₁, h₂,
      ktParity_tmul, ktParity_tmul, map_one]
    have hmn : ∀ a b : KTAlg R M V, a * (-b) = -(a * b) := fun a b => by
      apply add_right_cancel (b := a * b)
      rw [← mul_add, neg_add_cancel, mul_zero, neg_add_cancel]
    have hnm : ∀ a b : KTAlg R M V, (-a) * b = -(a * b) := fun a b => by
      apply add_right_cancel (b := a * b)
      rw [← add_mul, neg_add_cancel, zero_mul, neg_add_cancel]
    rw [hmn, hnm]
    abel
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, neg_add]

private lemma ktDiff_tmul (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktDiff φ δ (s ⊗ₜ[R] x) =
      s ⊗ₜ[R] koszulDiff φ x + tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := rfl

private lemma ktDiff_one_tmul_ι (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (m : M) :
    ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m) =
      algebraMap R (KTAlg R M V) (φ m) := by
  rw [ktDiff_tmul, tateDer_one, zero_mul, add_zero, koszulDiff_ι,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.tmul_smul]
  rfl

private lemma ktDiff_ι_tmul_one (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (v : V) :
    ktDiff φ δ (SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)) =
      (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v) := by
  have h1 : koszulDiff φ (1 : ExteriorAlgebra R M) = 0 := by
    simpa using koszulDiff_algebraMap φ (1 : R)
  rw [ktDiff_tmul, h1, TensorProduct.tmul_zero, zero_add, tateDer_ι]
  exact mul_one _

private lemma ktDiff_mul (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (a b : KTAlg R M V) :
    ktDiff φ δ (a * b) = ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]
    abel
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂]
      abel
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ktDiff_tmul, ktDiff_tmul, ktDiff_tmul,
        ktParity_tmul, koszulDiff_mul, TensorProduct.tmul_add, tateDer_mul,
        add_mul, mul_add, add_mul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have hterm1 : tateDer δ s₁ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₁) * (s₂ ⊗ₜ[R] x₂) =
          tateDer δ s₁ * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) *
            ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂)) := by
        rw [mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul]
      have hterm2 : (s₁ ⊗ₜ[R] parityAut R M x₁) *
          (tateDer δ s₂ * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂)) =
          (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * tateDer δ s₂ *
            ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂)) := by
        have hsplit : s₁ ⊗ₜ[R] parityAut R M x₁ =
            (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) *
              ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x₁) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hsplit, mul_assoc, ← mul_assoc ((1 : SymmetricAlgebra R V) ⊗ₜ[R] parityAut R M x₁),
          tateDer_comm_tmul, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          ← mul_assoc]
      rw [hterm1, hterm2]
      abel

private lemma ktParity_ktDiff (φ : M →ₗ[R] R) (δ : V →ₗ[R] M) (a : KTAlg R M V) :
    ktParity R M V (ktDiff φ δ a) = -ktDiff φ δ (ktParity R M V a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel
  | tmul s x =>
    rw [ktDiff_tmul, ktParity_tmul, ktDiff_tmul, map_add, ktParity_tmul,
      parityAut_koszulDiff, TensorProduct.tmul_neg, ktParity_mul, ktParity_tateDer,
      ktParity_tmul]
    have hnm : ∀ a b : KTAlg R M V, (-a) * b = -(a * b) := fun a b => by
      apply add_right_cancel (b := a * b)
      rw [← add_mul, neg_add_cancel, zero_mul, neg_add_cancel]
    rw [hnm]
    abel

private lemma ktDiff_comp_self (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
    (hφδ : φ.comp δ = 0) (a : KTAlg R M V) :
    ktDiff φ δ (ktDiff φ δ a) = 0 := by
  have hmul : ∀ x y : KTAlg R M V,
      ktDiff φ δ (ktDiff φ δ x) = 0 → ktDiff φ δ (ktDiff φ δ y) = 0 →
      ktDiff φ δ (ktDiff φ δ (x * y)) = 0 := by
    intro x y hx hy
    rw [ktDiff_mul, map_add, ktDiff_mul, ktDiff_mul, hx, hy, zero_mul, zero_add,
      mul_zero, add_zero, ktParity_ktDiff, ← add_mul, neg_add_cancel, zero_mul]
  have h1 : ktDiff φ δ (1 : KTAlg R M V) = 0 := by
    change ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] (1 : ExteriorAlgebra R M)) = 0
    have hk1 : koszulDiff φ (1 : ExteriorAlgebra R M) = 0 := by
      simpa using koszulDiff_algebraMap φ (1 : R)
    rw [ktDiff_tmul, hk1, tateDer_one, TensorProduct.tmul_zero, zero_mul, add_zero]
  have halg : ∀ r : R, ktDiff φ δ (algebraMap R (KTAlg R M V) r) = 0 := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hsym : ∀ s : SymmetricAlgebra R V,
      ktDiff φ δ (ktDiff φ δ (s ⊗ₜ[R] (1 : ExteriorAlgebra R M))) = 0 := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      have heq : algebraMap R (SymmetricAlgebra R V) r ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
          algebraMap R (KTAlg R M V) r := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
      rw [heq, halg, map_zero]
    | ι v =>
      rw [ktDiff_ι_tmul_one, ktDiff_one_tmul_ι]
      have h0 : φ (δ v) = 0 := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hφδ v
      rw [h0, map_zero]
    | mul s₁ s₂ hs₁ hs₂ =>
      have heq : (s₁ * s₂) ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
          (s₁ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * (s₂ ⊗ₜ[R] (1 : ExteriorAlgebra R M)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [heq]
      exact hmul _ _ hs₁ hs₂
    | add s₁ s₂ hs₁ hs₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, hs₁, hs₂, add_zero]
  have hext : ∀ x : ExteriorAlgebra R M,
      ktDiff φ δ (ktDiff φ δ ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x)) = 0 := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      have heq : (1 : SymmetricAlgebra R V) ⊗ₜ[R] algebraMap R (ExteriorAlgebra R M) r =
          algebraMap R (KTAlg R M V) r := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul]
        rfl
      rw [heq, halg, map_zero]
    | ι m =>
      rw [ktDiff_one_tmul_ι, halg]
    | mul x₁ x₂ hx₁ hx₂ =>
      have heq : (1 : SymmetricAlgebra R V) ⊗ₜ[R] (x₁ * x₂) =
          ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₁) * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x₂) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [heq]
      exact hmul _ _ hx₁ hx₂
    | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx₁, hx₂, add_zero]
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ => simp [map_add, ha₁, ha₂]
  | tmul s x =>
    have heq : s ⊗ₜ[R] x =
        (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [heq]
    exact hmul _ _ (hsym s) (hext x)

private lemma ktMap_mul (f : M →ₗ[R] N) (g : V →ₗ[R] W) (a b : KTAlg R M V) :
    TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (a * b) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a *
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | tmul s₂ x₂ =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]

private lemma tateDer_symMap (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N)
    (f : M →ₗ[R] N) (g : V →ₗ[R] W) (hfg : f.comp δ = δ'.comp g)
    (s : SymmetricAlgebra R V) :
    tateDer δ' (symMap g s) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (tateDer δ s) := by
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, tateDer_one, smul_zero,
      Algebra.algebraMap_eq_smul_one, map_smul, tateDer_one, smul_zero, map_zero]
  | ι v =>
    have hgv : symMap g (SymmetricAlgebra.ι R V v) = SymmetricAlgebra.ι R W (g v) := by
      simp [symMap]
    have hδ : f (δ v) = δ' (g v) := by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hfg v
    rw [hgv, tateDer_ι, tateDer_ι, TensorProduct.map_tmul]
    change (1 : SymmetricAlgebra R W) ⊗ₜ[R] ExteriorAlgebra.ι R (δ' (g v)) =
      symMap g 1 ⊗ₜ[R] extMap f (ExteriorAlgebra.ι R (δ v))
    rw [map_one]
    have he : extMap f (ExteriorAlgebra.ι R (δ v)) = ExteriorAlgebra.ι R (f (δ v)) := by
      simp [extMap]
    rw [he, hδ]
  | mul s₁ s₂ h₁ h₂ =>
    rw [map_mul, tateDer_mul, tateDer_mul, map_add, ktMap_mul, ktMap_mul, h₁, h₂]
    simp [TensorProduct.map_tmul]
  | add s₁ s₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, map_add, h₁, h₂]

private lemma ktDiff_map (φ : M →ₗ[R] R) (ψ : N →ₗ[R] R) (δ : V →ₗ[R] M) (δ' : W →ₗ[R] N)
    (f : M →ₗ[R] N) (g : V →ₗ[R] W) (hψf : ψ.comp f = φ) (hfg : f.comp δ = δ'.comp g)
    (a : KTAlg R M V) :
    ktDiff ψ δ' (TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap a) =
      TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (ktDiff φ δ a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | tmul s x =>
    rw [TensorProduct.map_tmul, ktDiff_tmul, ktDiff_tmul, map_add, TensorProduct.map_tmul,
      ktMap_mul, TensorProduct.map_tmul]
    change symMap g s ⊗ₜ[R] koszulDiff ψ (extMap f x) +
        tateDer δ' (symMap g s) * ((1 : SymmetricAlgebra R W) ⊗ₜ[R] extMap f x) =
      symMap g s ⊗ₜ[R] extMap f (koszulDiff φ x) +
        TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap (tateDer δ s) *
          (symMap g 1 ⊗ₜ[R] extMap f x)
    rw [koszulDiff_extMap φ ψ f hψf x, tateDer_symMap δ δ' f g hfg s, map_one]

end Part2

section Part4

variable {R M V : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V]

private lemma ktAug_tmul (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktAug R M V (s ⊗ₜ[R] x) =
      SymmetricAlgebra.lift (0 : V →ₗ[R] R) s *
        ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), fun _ => by simp⟩ x := rfl

private lemma ktAug_mul (a b : KTAlg R M V) :
    ktAug R M V (a * b) = ktAug R M V a * ktAug R M V b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, ktAug_tmul, ktAug_tmul, ktAug_tmul,
        map_mul, map_mul]
      ring

private lemma ktIndecM_mul (a b : KTAlg R M V) :
    ktIndecM R M V (a * b) =
      ktAug R M V a • ktIndecM R M V b + ktAug R M V b • ktIndecM R M V a := by
  letI : Module Rᵐᵒᵖ M :=
    { smul := fun r m => r.unop • m
      one_smul := fun m => one_smul R m
      mul_smul := fun r s m => by
        change (s.unop * r.unop) • m = r.unop • (s.unop • m)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s m => add_smul r.unop s.unop m
      zero_smul := fun m => zero_smul R m }
  haveI : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
  let augS : SymmetricAlgebra R V →ₐ[R] R := SymmetricAlgebra.lift (0 : V →ₗ[R] R)
  let augE : ExteriorAlgebra R M →ₐ[R] R := ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩
  let projE : ExteriorAlgebra R M →ₐ[R] TrivSqZeroExt R M :=
    ExteriorAlgebra.lift R
      ⟨{ toFun := TrivSqZeroExt.inr
         map_add' := fun m₁ m₂ => TrivSqZeroExt.inr_add R m₁ m₂
         map_smul' := fun r m => TrivSqZeroExt.inr_smul R r m },
       fun m => TrivSqZeroExt.inr_mul_inr R m m⟩
  have hfstE : ∀ x : ExteriorAlgebra R M, TrivSqZeroExt.fst (projE x) = augE x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    | ι m => simp [projE, augE]
    | mul x₁ x₂ h₁ h₂ => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, TrivSqZeroExt.fst_add, h₁, h₂]
  have hsndE : ∀ x₁ x₂ : ExteriorAlgebra R M,
      TrivSqZeroExt.snd (projE (x₁ * x₂)) =
        augE x₁ • TrivSqZeroExt.snd (projE x₂) + augE x₂ • TrivSqZeroExt.snd (projE x₁) := by
    intro x₁ x₂
    rw [map_mul, TrivSqZeroExt.snd_mul, hfstE, hfstE]
    rfl
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, add_smul, smul_add]
    abel
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, add_smul, smul_add]
      abel
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change augS (s₁ * s₂) • TrivSqZeroExt.snd (projE (x₁ * x₂)) =
        (augS s₁ * augE x₁) • (augS s₂ • TrivSqZeroExt.snd (projE x₂)) +
        (augS s₂ * augE x₂) • (augS s₁ • TrivSqZeroExt.snd (projE x₁))
      rw [map_mul, hsndE, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring

private lemma ktIndecV_mul (a b : KTAlg R M V) :
    ktIndecV R M V (a * b) =
      ktAug R M V a • ktIndecV R M V b + ktAug R M V b • ktIndecV R M V a := by
  letI : Module Rᵐᵒᵖ V :=
    { smul := fun r v => r.unop • v
      one_smul := fun v => one_smul R v
      mul_smul := fun r s v => by
        change (s.unop * r.unop) • v = r.unop • (s.unop • v)
        rw [mul_comm, mul_smul]
      smul_zero := fun r => smul_zero r.unop
      smul_add := fun r x y => smul_add r.unop x y
      add_smul := fun r s v => add_smul r.unop s.unop v
      zero_smul := fun v => zero_smul R v }
  haveI : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
  let augS : SymmetricAlgebra R V →ₐ[R] R := SymmetricAlgebra.lift (0 : V →ₗ[R] R)
  let augE : ExteriorAlgebra R M →ₐ[R] R := ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩
  let projS : SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt R V :=
    SymmetricAlgebra.lift
      { toFun := TrivSqZeroExt.inr
        map_add' := fun v₁ v₂ => TrivSqZeroExt.inr_add R v₁ v₂
        map_smul' := fun r v => TrivSqZeroExt.inr_smul R r v }
  have hfstS : ∀ s : SymmetricAlgebra R V, TrivSqZeroExt.fst (projS s) = augS s := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    | ι v => simp [projS, augS]
    | mul s₁ s₂ h₁ h₂ => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, h₁, h₂]
    | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, TrivSqZeroExt.fst_add, h₁, h₂]
  have hsndS : ∀ s₁ s₂ : SymmetricAlgebra R V,
      TrivSqZeroExt.snd (projS (s₁ * s₂)) =
        augS s₁ • TrivSqZeroExt.snd (projS s₂) + augS s₂ • TrivSqZeroExt.snd (projS s₁) := by
    intro s₁ s₂
    rw [map_mul, TrivSqZeroExt.snd_mul, hfstS, hfstS]
    rfl
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂, add_smul, smul_add]
    abel
  | tmul s₁ x₁ =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b₁ b₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂, add_smul, smul_add]
      abel
    | tmul s₂ x₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change augE (x₁ * x₂) • TrivSqZeroExt.snd (projS (s₁ * s₂)) =
        (augS s₁ * augE x₁) • (augE x₂ • TrivSqZeroExt.snd (projS s₂)) +
        (augS s₂ * augE x₂) • (augE x₁ • TrivSqZeroExt.snd (projS s₁))
      rw [map_mul, hsndS, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring

end Part4

theorem main_proof : type_of% @OMA.S_mo_130337.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R M _ _ _ φ a b m
    exact ⟨koszulDiff_ι φ m, koszulDiff_mul φ a b, koszulDiff_comp_self φ a⟩
  · intro R M N _ _ _ _ _ φ ψ f h a
    exact koszulDiff_extMap φ ψ f h a
  · intro R M V _ _ _ _ _ φ δ hφδ
    exact ⟨ktDiff_one_tmul_ι φ δ, ktDiff_ι_tmul_one φ δ,
      ktDiff_mul φ δ, ktDiff_comp_self φ δ hφδ⟩
  · intro R M N V W _ _ _ _ _ _ _ _ _ φ ψ δ δ' f g hψf hfg a
    exact ktDiff_map φ ψ δ δ' f g hψf hfg a
  · intro R M _ _ _ φ m hm
    refine ⟨SymmetricAlgebra.ι R (LinearMap.ker φ) ⟨m, hm⟩ ⊗ₜ[R] (1 : ExteriorAlgebra R M), ?_⟩
    exact ktDiff_ι_tmul_one φ (LinearMap.ker φ).subtype ⟨m, hm⟩
  · intro R M V _ _ _ _ _ m v a b
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change SymmetricAlgebra.lift (0 : V →ₗ[R] R) 1 *
        ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), fun _ => by simp⟩ 1 = 1
      simp
    · change SymmetricAlgebra.lift (0 : V →ₗ[R] R) 1 *
        ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), fun _ => by simp⟩ (ExteriorAlgebra.ι R m) = 0
      simp
    · change SymmetricAlgebra.lift (0 : V →ₗ[R] R) (SymmetricAlgebra.ι R V v) *
        ExteriorAlgebra.lift R ⟨(0 : M →ₗ[R] R), fun _ => by simp⟩ 1 = 0
      simp
    · simp [ktIndecM]
    · simp [ktIndecM]
    · simp [ktIndecV]
    · simp [ktIndecV]
    · intro ha hb
      exact ⟨by rw [ktIndecM_mul, ha, hb, zero_smul, zero_smul, add_zero],
        by rw [ktIndecV_mul, ha, hb, zero_smul, zero_smul, add_zero]⟩

end OMA.S_mo_130337_Proof

theorem OMA.solution : type_of% @OMA.S_mo_130337.main :=
  OMA.S_mo_130337_Proof.main_proof
