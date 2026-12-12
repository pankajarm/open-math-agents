import OMAStatements.S_mo_295356
import Mathlib
-- Credit: @pankajarm

namespace OMA.P295356
open OMA.S_mo_295356
open scoped TensorProduct
open MvPolynomial

abbrev Ex (n : ℕ) := Fin n →₀ ℕ

/-- falling factorial coefficient -/
noncomputable def cf {n : ℕ} (β γ : Ex n) : ℂ := ∏ i, ((γ i).descFactorial (β i) : ℂ)

noncomputable def DOp {n : ℕ} (β : Ex n) : Module.End ℂ (Polynomials n) :=
  (basisMonomials (Fin n) ℂ).constr ℂ (fun γ => monomial (γ - β) (cf β γ))

theorem DOp_monomial {n : ℕ} (β γ : Ex n) (a : ℂ) :
    DOp β (monomial γ a) = monomial (γ - β) (a * cf β γ) := by
  have : monomial γ a = a • (basisMonomials (Fin n) ℂ γ) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, DOp, Module.Basis.constr_basis, smul_monomial, smul_eq_mul]

theorem cf_zero {n : ℕ} (γ : Ex n) : cf 0 γ = 1 := by
  simp [cf]

theorem DOp_zero {n : ℕ} : DOp (0 : Ex n) = 1 := by
  apply (basisMonomials (Fin n) ℂ).ext
  intro γ
  rw [coe_basisMonomials, DOp_monomial, cf_zero, tsub_zero, one_mul, Module.End.one_apply]

theorem cf_succ {n : ℕ} (β γ : Ex n) (i : Fin n) :
    cf (β + Finsupp.single i 1) γ = (γ i : ℂ) * cf β (γ - Finsupp.single i 1) := by
  unfold cf
  have h : ∀ j, ((γ j).descFactorial ((β + Finsupp.single i 1 : Ex n) j) : ℂ) =
      (if j = i then (γ i : ℂ) else 1) *
        (((γ - Finsupp.single i 1 : Ex n) j).descFactorial (β j) : ℂ) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_tsub,
        Pi.sub_apply, if_true]
      rcases Nat.eq_zero_or_pos (γ j) with h0 | hpos
      · rw [h0]; simp
      · obtain ⟨m, hm⟩ : ∃ m, γ j = m + 1 := ⟨γ j - 1, by omega⟩
        rw [hm, Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
        push_cast; ring
    · simp [hj]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i]
  simp

theorem DOp_succ {n : ℕ} (β : Ex n) (i : Fin n) :
    DOp (β + Finsupp.single i 1) = DOp β * (pderiv i).toLinearMap := by
  apply (basisMonomials (Fin n) ℂ).ext
  intro γ
  rw [coe_basisMonomials, DOp_monomial, Module.End.mul_apply]
  erw [pderiv_monomial]
  rw [DOp_monomial, cf_succ]
  congr 1
  · rw [tsub_tsub, add_comm]
  · ring

theorem ex_induction {n : ℕ} {Pr : Ex n → Prop} (h0 : Pr 0)
    (hs : ∀ β i, Pr β → Pr (β + Finsupp.single i 1)) : ∀ β, Pr β := by
  intro β
  induction β using Finsupp.induction with
  | zero => exact h0
  | single_add a b f _ _ ih =>
    have key : ∀ k : ℕ, Pr (Finsupp.single a k + f) := by
      intro k
      induction k with
      | zero => simpa using ih
      | succ k ihk =>
        have := hs _ a ihk
        rwa [add_right_comm, ← Finsupp.single_add] at this
    exact key b


theorem DOp_mem {n : ℕ} (β : Ex n) : DOp β ∈ weylSubalgebra n := by
  refine ex_induction (Pr := fun β => DOp β ∈ weylSubalgebra n) ?_ ?_ β
  · rw [DOp_zero]; exact Subalgebra.one_mem _
  · intro β i h
    rw [DOp_succ]
    exact Subalgebra.mul_mem _ h (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

noncomputable def TT (n : ℕ) : Submodule ℂ (Module.End ℂ (Polynomials n)) :=
  Submodule.span ℂ (Set.range fun p : Polynomials n × Ex n => Algebra.lmul ℂ _ p.1 * DOp p.2)

theorem gen_mem {n : ℕ} (f : Polynomials n) (β : Ex n) :
    Algebra.lmul ℂ _ f * DOp β ∈ TT n :=
  Submodule.subset_span ⟨(f, β), rfl⟩

theorem TT_mul_pderiv {n : ℕ} (i : Fin n) {x : Module.End ℂ (Polynomials n)} (hx : x ∈ TT n) :
    x * (pderiv i).toLinearMap ∈ TT n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨f, β⟩, rfl⟩ := hy
    rw [mul_assoc, ← DOp_succ]; exact gen_mem _ _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem TT_mul_DOp {n : ℕ} (γ : Ex n) {x : Module.End ℂ (Polynomials n)} (hx : x ∈ TT n) :
    x * DOp γ ∈ TT n := by
  refine ex_induction (Pr := fun γ => x * DOp γ ∈ TT n) ?_ ?_ γ
  · rw [DOp_zero, mul_one]; exact hx
  · intro γ i h
    rw [DOp_succ, ← mul_assoc]; exact TT_mul_pderiv i h

theorem lmul_mul_TT {n : ℕ} (f : Polynomials n) {x : Module.End ℂ (Polynomials n)}
    (hx : x ∈ TT n) : Algebra.lmul ℂ _ f * x ∈ TT n := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨g, β⟩, rfl⟩ := hy
    rw [← mul_assoc, ← map_mul]; exact gen_mem _ _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem pderiv_comm_lmul {n : ℕ} (i : Fin n) (g : Polynomials n) :
    (pderiv i).toLinearMap * Algebra.lmul ℂ _ g =
      Algebra.lmul ℂ _ g * (pderiv i).toLinearMap + Algebra.lmul ℂ _ (pderiv i g) := by
  refine LinearMap.ext fun p => ?_
  show pderiv i (g * p) = g * pderiv i p + pderiv i g * p
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem DOp_mul_lmul {n : ℕ} (β : Ex n) : ∀ g : Polynomials n, DOp β * Algebra.lmul ℂ _ g ∈ TT n := by
  refine ex_induction (Pr := fun β => ∀ g : Polynomials n, DOp β * Algebra.lmul ℂ _ g ∈ TT n)
    ?_ ?_ β
  · intro g
    rw [DOp_zero, one_mul]
    have := gen_mem g 0
    rwa [DOp_zero, mul_one] at this
  · intro β i h g
    rw [DOp_succ, mul_assoc, pderiv_comm_lmul, mul_add, ← mul_assoc]
    exact Submodule.add_mem _ (TT_mul_pderiv i (h g)) (h _)

theorem TT_mul {n : ℕ} {x y : Module.End ℂ (Polynomials n)} (hx : x ∈ TT n) (hy : y ∈ TT n) :
    x * y ∈ TT n := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨f, β⟩, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨⟨g, γ⟩, rfl⟩ := hb
      show Algebra.lmul ℂ _ f * DOp β * (Algebra.lmul ℂ _ g * DOp γ) ∈ TT n
      rw [mul_assoc, ← mul_assoc (DOp β)]
      exact lmul_mul_TT f (TT_mul_DOp γ (DOp_mul_lmul β g))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem one_mem_TT (n : ℕ) : (1 : Module.End ℂ (Polynomials n)) ∈ TT n := by
  have := gen_mem (1 : Polynomials n) 0
  rwa [DOp_zero, mul_one, map_one] at this

noncomputable def TTalg (n : ℕ) : Subalgebra ℂ (Module.End ℂ (Polynomials n)) where
  carrier := TT n
  mul_mem' := TT_mul
  add_mem' := Submodule.add_mem _
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_TT n)

theorem weyl_le_TT (n : ℕ) : weylSubalgebra n ≤ TTalg n := by
  apply Algebra.adjoin_le
  rintro x (⟨f, rfl⟩ | ⟨i, rfl⟩)
  · have := gen_mem f 0
    rwa [DOp_zero, mul_one] at this
  · have := gen_mem (1 : Polynomials n) (0 + Finsupp.single i 1)
    rwa [DOp_succ, DOp_zero, map_one, one_mul, one_mul] at this


noncomputable def Phi (n : ℕ) : (Ex n →₀ Polynomials n) →ₗ[ℂ] Module.End ℂ (Polynomials n) :=
  Finsupp.lsum ℂ fun β => (LinearMap.mulRight ℂ (DOp β)) ∘ₗ (Algebra.lmul ℂ (Polynomials n)).toLinearMap

theorem Phi_apply {n : ℕ} (c : Ex n →₀ Polynomials n) :
    Phi n c = c.sum fun β f => Algebra.lmul ℂ _ f * DOp β := by
  rw [Phi, Finsupp.lsum_apply]; rfl

theorem Phi_mem {n : ℕ} (c : Ex n →₀ Polynomials n) : Phi n c ∈ weylSubalgebra n := by
  rw [Phi_apply]
  exact Subalgebra.sum_mem _ fun β _ => Subalgebra.mul_mem _
    (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)) (DOp_mem β)

theorem cf_eq_zero {n : ℕ} {β ν : Ex n} (h : ¬ β ≤ ν) : cf β ν = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero]

theorem cf_self {n : ℕ} (ν : Ex n) : cf ν ν ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [Nat.descFactorial_self]
  exact_mod_cast (Nat.factorial_pos _).ne'

theorem Phi_injective (n : ℕ) : Function.Injective (Phi n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  by_contra hne
  have hsupp : (c.support : Set (Ex n)).Nonempty := by
    rw [Finset.coe_nonempty, Finsupp.support_nonempty_iff]; exact hne
  obtain ⟨ν, hν⟩ := c.support.finite_toSet.exists_minimal hsupp
  have hνs : ν ∈ c.support := hν.prop
  have h1 := LinearMap.congr_fun hc (monomial ν 1)
  rw [Phi_apply, LinearMap.zero_apply, Finsupp.sum, LinearMap.sum_apply,
    Finset.sum_eq_single ν] at h1
  · rw [Module.End.mul_apply, DOp_monomial, tsub_self, one_mul] at h1
    change c ν * monomial 0 (cf ν ν) = 0 at h1
    rw [← C_apply, mul_comm, C_mul', smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact cf_self ν h1
    · exact (Finsupp.mem_support_iff.mp hνs) h1
  · intro β hβ hβν
    rw [Module.End.mul_apply, DOp_monomial, one_mul, cf_eq_zero]
    · change c β * monomial _ 0 = 0
      rw [monomial_zero, mul_zero]
    · intro hle
      exact hβν (le_antisymm hle (hν.2 hβ hle))
  · intro h; exact absurd hνs h

theorem Phi_surj {n : ℕ} (w : Weyl n) : ∃ c, Phi n c = w := by
  have hw : (w : Module.End ℂ (Polynomials n)) ∈ TT n := weyl_le_TT n w.2
  have : TT n ≤ LinearMap.range (Phi n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, β⟩, rfl⟩
    exact ⟨Finsupp.single β f, by rw [Phi_apply, Finsupp.sum_single_index (by simp)]⟩
  exact this hw

noncomputable def PhiW (n : ℕ) : (Ex n →₀ Polynomials n) →ₗ[ℂ] Weyl n where
  toFun c := ⟨Phi n c, Phi_mem c⟩
  map_add' a b := Subtype.ext (map_add (Phi n) a b)
  map_smul' r a := Subtype.ext (map_smul (Phi n) r a)

noncomputable def weylEquiv (n : ℕ) : (Ex n →₀ Polynomials n) ≃ₗ[ℂ] Weyl n :=
  LinearEquiv.ofBijective (PhiW n)
    ⟨fun a b h => Phi_injective n (congrArg Subtype.val h),
     fun w => by obtain ⟨c, hc⟩ := Phi_surj w; exact ⟨c, Subtype.ext hc⟩⟩

theorem weylEquiv_single {n : ℕ} (β : Ex n) (f : Polynomials n) :
    weylEquiv n (Finsupp.single β f) = multiplyPolynomial n f * ⟨DOp β, DOp_mem β⟩ := by
  apply Subtype.ext
  show Phi n (Finsupp.single β f) = _
  rw [Phi_apply, Finsupp.sum_single_index (by simp)]
  rfl


noncomputable def Psi (n : ℕ) : (Ex n →₀ Functions n) ≃ₗ[ℂ] Forward n :=
  (TensorProduct.finsuppLeft ℂ ℂ (Polynomials n) (Polynomials n) (Ex n)).symm ≪≫ₗ
    TensorProduct.congr (weylEquiv n) (LinearEquiv.refl ℂ (Polynomials n))

theorem Psi_single {n : ℕ} (β : Ex n) (a b : Polynomials n) :
    Psi n (Finsupp.single β (a ⊗ₜ b)) = (multiplyPolynomial n a * ⟨DOp β, DOp_mem β⟩) ⊗ₜ b := by
  simp only [Psi, LinearEquiv.trans_apply, TensorProduct.finsuppLeft_symm_apply_single,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, weylEquiv_single]

theorem Psi_smul {n : ℕ} (f : Functions n) (c : Ex n →₀ Functions n) :
    Psi n (f • c) = forwardFunctions n f * Psi n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [smul_add, map_add, hc, hd, map_add, mul_add]
  | single β x =>
    rw [Finsupp.smul_single, smul_eq_mul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, Finsupp.single_add, map_add, hx, hy, Finsupp.single_add, map_add, mul_add]
    | tmul a b =>
      induction f using TensorProduct.induction_on with
      | zero => simp
      | add f g hf hg => rw [add_mul, Finsupp.single_add, map_add, hf, hg, map_add, add_mul]
      | tmul y z =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Psi_single, Psi_single, forwardFunctions,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_mul,
          mul_assoc]
        rfl

noncomputable def PsiF (n : ℕ) : (Ex n →₀ Functions n) ≃ₗ[Functions n] Forward n :=
  { Psi n with
    map_smul' := fun f c => Psi_smul f c }

noncomputable def forwardBasis (n : ℕ) : Module.Basis (Ex n) (Functions n) (Forward n) :=
  Module.Basis.ofRepr (PsiF n).symm

universe u

noncomputable def liftedBasis (n : ℕ) :
    Module.Basis (Ex n) (ULift.{u} (Functions n)) (ULift.{u} (Forward n)) :=
  letI : Module (ULift.{u} (Functions n)) (Forward n) := ULift.module
  Module.Basis.ofRepr
    { toFun := fun x => ((forwardBasis n).repr x.down).mapRange ULift.up rfl
      invFun := fun c => ULift.up ((forwardBasis n).repr.symm (c.mapRange ULift.down rfl))
      left_inv := fun x => by
        apply ULift.ext
        have h : ∀ g : Ex n →₀ Functions n,
            (g.mapRange ULift.up.{u} rfl).mapRange ULift.down rfl = g := fun g => by
          ext; simp
        show (forwardBasis n).repr.symm _ = x.down
        rw [h]; exact (forwardBasis n).repr.symm_apply_apply x.down
      right_inv := fun c => by
        ext β
        simp
      map_add' := fun x y => by
        ext β
        simp
      map_smul' := fun r x => by
        ext β
        simp }

theorem torVanish (V : Type u) [AddCommGroup V] [Module ℂ V] : positiveTorVanishes V := by
  intro i
  let _ : AddCommGroup (Forward (Module.finrank ℂ V)) :=
    TensorProduct.addCommGroup (R := ℂ) (M := Weyl _) (N := Polynomials _)
  let _ : Module (ULift.{u} (Functions (Module.finrank ℂ V))) (Forward (Module.finrank ℂ V)) :=
    ULift.module
  let _ : AddCommGroup (ULift.{u} (Forward (Module.finrank ℂ V))) := ULift.addCommGroup
  have : CategoryTheory.Projective
      (ModuleCat.of (ULift.{u} (Functions (Module.finrank ℂ V)))
        (ULift.{u} (Forward (Module.finrank ℂ V)))) :=
    ModuleCat.projective_of_free (liftedBasis.{u} (Module.finrank ℂ V))
  exact CategoryTheory.isZero_Tor_succ_of_projective _ _ _ i


section IsoPart

open TensorProduct

instance forwardTower (n : ℕ) : IsScalarTower ℂ (Functions n) (Forward n) :=
  multiplicationScalarTower (R := Functions n) (A := Forward n) (forwardFunctions n)

noncomputable def m1 (n : ℕ) : Polynomials n ⊗[ℂ] Weyl n →ₗ[ℂ] Weyl n :=
  LinearMap.mul' ℂ (Weyl n) ∘ₗ TensorProduct.map (multiplyPolynomial n).toLinearMap LinearMap.id

noncomputable def m2 (n : ℕ) : (Weyl n)ᵐᵒᵖ ⊗[ℂ] Polynomials n →ₗ[ℂ] (Weyl n)ᵐᵒᵖ :=
  LinearMap.mul' ℂ (Weyl n)ᵐᵒᵖ ∘ₗ
    TensorProduct.map (multiplyPolynomialOpposite n).toLinearMap LinearMap.id ∘ₗ
      (TensorProduct.comm ℂ _ _).toLinearMap

noncomputable def PiM (n : ℕ) : BackwardCore n ⊗[ℂ] Forward n →ₗ[ℂ] ProductWeylCoordinates n :=
  TensorProduct.map (m1 n) (m2 n) ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).toLinearMap

theorem PiM_tmul {n : ℕ} (a : Polynomials n) (r : (Weyl n)ᵐᵒᵖ) (w : Weyl n) (b : Polynomials n) :
    PiM n ((a ⊗ₜ r) ⊗ₜ (w ⊗ₜ b)) =
      (multiplyPolynomial n a * w) ⊗ₜ (multiplyPolynomialOpposite n b * r) := by
  simp [PiM, m1, m2]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def nuT (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Backward V ⊗[ℂ] Forward (Module.finrank ℂ V) →ₗ[ℂ] TwistedWeyl V :=
  TensorProduct.map (PiM _) LinearMap.id ∘ₗ (TensorProduct.rightComm ℂ _ _ _).toLinearMap

theorem nuT_tmul (a : Polynomials (Module.finrank ℂ V)) (r : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ)
    (d : Determinant V) (w : Weyl (Module.finrank ℂ V)) (b : Polynomials (Module.finrank ℂ V)) :
    nuT V (((a ⊗ₜ r) ⊗ₜ d) ⊗ₜ (w ⊗ₜ b)) =
      ((multiplyPolynomial _ a * w) ⊗ₜ (multiplyPolynomialOpposite _ b * r)) ⊗ₜ d := by
  simp [nuT, PiM_tmul]


theorem bc_smul_eq {n : ℕ} (f : Functions n) (u : BackwardCore n) :
    f • u = backwardFunctions n f * u := rfl

theorem fw_smul_eq {n : ℕ} (f : Functions n) (u : Forward n) :
    f • u = forwardFunctions n f * u := rfl

theorem pwc_smul_eq {n : ℕ} (f : Functions n) (u : ProductWeylCoordinates n) :
    f • u = productFunctions n f * u := rfl

theorem bc_smul {n : ℕ} (g h a : Polynomials n) (r : (Weyl n)ᵐᵒᵖ) :
    (g ⊗ₜ[ℂ] h : Functions n) • (a ⊗ₜ[ℂ] r : BackwardCore n) =
      (g * a) ⊗ₜ (multiplyPolynomialOpposite n h * r) := by
  show backwardFunctions n (g ⊗ₜ h) * (a ⊗ₜ r) = _
  simp [backwardFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem fw_smul {n : ℕ} (g h b : Polynomials n) (w : Weyl n) :
    (g ⊗ₜ[ℂ] h : Functions n) • (w ⊗ₜ[ℂ] b : Forward n) =
      (multiplyPolynomial n g * w) ⊗ₜ (h * b) := by
  show forwardFunctions n (g ⊗ₜ h) * (w ⊗ₜ b) = _
  simp [forwardFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem pwc_smul {n : ℕ} (g h : Polynomials n) (w : Weyl n) (r : (Weyl n)ᵐᵒᵖ) :
    (g ⊗ₜ[ℂ] h : Functions n) • (w ⊗ₜ[ℂ] r : ProductWeylCoordinates n) =
      (multiplyPolynomial n g * w) ⊗ₜ (multiplyPolynomialOpposite n h * r) := by
  show productFunctions n (g ⊗ₜ h) * (w ⊗ₜ r) = _
  simp [productFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem bF_mul {n : ℕ} (g h a : Polynomials n) (r : (Weyl n)ᵐᵒᵖ) :
    backwardFunctions n (g ⊗ₜ[ℂ] h) * (a ⊗ₜ[ℂ] r) =
      (g * a) ⊗ₜ (multiplyPolynomialOpposite n h * r) := by
  simp [backwardFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem fF_mul {n : ℕ} (g h b : Polynomials n) (w : Weyl n) :
    forwardFunctions n (g ⊗ₜ[ℂ] h) * (w ⊗ₜ[ℂ] b) =
      (multiplyPolynomial n g * w) ⊗ₜ (h * b) := by
  simp [forwardFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem pF_mul {n : ℕ} (g h : Polynomials n) (w : Weyl n) (r : (Weyl n)ᵐᵒᵖ) :
    productFunctions n (g ⊗ₜ[ℂ] h) * (w ⊗ₜ[ℂ] r) =
      (multiplyPolynomial n g * w) ⊗ₜ (multiplyPolynomialOpposite n h * r) := by
  simp [productFunctions, Algebra.TensorProduct.tmul_mul_tmul]

theorem mpo_comm {n : ℕ} (b h : Polynomials n) (r : (Weyl n)ᵐᵒᵖ) :
    multiplyPolynomialOpposite n b * (multiplyPolynomialOpposite n h * r) =
      multiplyPolynomialOpposite n h * (multiplyPolynomialOpposite n b * r) := by
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm]

set_option maxHeartbeats 2000000 in
theorem nuT_smul_left (f : Functions (Module.finrank ℂ V)) (X : Backward V)
    (Y : Forward (Module.finrank ℂ V)) :
    nuT V ((f • X) ⊗ₜ Y) = f • nuT V (X ⊗ₜ Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y1 Y2 h1 h2 => rw [tmul_add, map_add, h1, h2, tmul_add, map_add, smul_add]
  | tmul w b =>
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X1 X2 h1 h2 => rw [smul_add, add_tmul, map_add, h1, h2, add_tmul, map_add, smul_add]
  | tmul u d =>
  induction u using TensorProduct.induction_on with
  | zero => rw [zero_tmul, smul_zero, zero_tmul, map_zero, smul_zero]
  | add u1 u2 h1 h2 =>
    rw [add_tmul, smul_add, add_tmul, map_add, h1, h2, add_tmul, map_add, smul_add]
  | tmul a r =>
  rw [TensorProduct.smul_tmul',
    bc_smul_eq, nuT_tmul, TensorProduct.smul_tmul', pwc_smul_eq]
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul, zero_tmul]
  | add f1 f2 h1 h2 => simp only [map_add, add_mul, add_tmul, h1, h2]
  | tmul g h =>
    rw [bF_mul, nuT_tmul, pF_mul, map_mul (multiplyPolynomial (Module.finrank ℂ V)) g a,
      mul_assoc, mpo_comm]

set_option maxHeartbeats 2000000 in
theorem nuT_smul_right (f : Functions (Module.finrank ℂ V)) (X : Backward V)
    (Y : Forward (Module.finrank ℂ V)) :
    nuT V (X ⊗ₜ (f • Y)) = f • nuT V (X ⊗ₜ Y) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y1 Y2 h1 h2 => rw [smul_add, tmul_add, map_add, h1, h2, tmul_add, map_add, smul_add]
  | tmul w b =>
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X1 X2 h1 h2 => rw [add_tmul, map_add, h1, h2, add_tmul, map_add, smul_add]
  | tmul u d =>
  induction u using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, map_zero, smul_zero]
  | add u1 u2 h1 h2 =>
    rw [add_tmul, add_tmul, map_add, h1, h2, add_tmul, map_add, smul_add]
  | tmul a r =>
  rw [fw_smul_eq, nuT_tmul, TensorProduct.smul_tmul', pwc_smul_eq]
  induction f using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul, tmul_zero, zero_tmul]
  | add f1 f2 h1 h2 => simp only [map_add, add_mul, tmul_add, add_tmul, h1, h2]
  | tmul g h =>
    rw [fF_mul, nuT_tmul, pF_mul]
    have e1 : multiplyPolynomial _ a * (multiplyPolynomial _ g * w) =
        multiplyPolynomial (Module.finrank ℂ V) g * (multiplyPolynomial _ a * w) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm a g]
    have e2 : multiplyPolynomialOpposite _ (h * b) * r =
        multiplyPolynomialOpposite (Module.finrank ℂ V) h * (multiplyPolynomialOpposite _ b * r) := by
      rw [map_mul, mul_assoc]
    rw [e1, e2]

noncomputable def bil (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Backward V →ₗ[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) →ₗ[Functions (Module.finrank ℂ V)] TwistedWeyl V :=
  LinearMap.mk₂ _ (fun X Y => nuT V (X ⊗ₜ Y))
    (fun X1 X2 Y => by rw [add_tmul, map_add])
    (fun f X Y => nuT_smul_left f X Y)
    (fun X Y1 Y2 => by rw [tmul_add, map_add])
    (fun f X Y => nuT_smul_right f X Y)

noncomputable def fwd (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) →ₗ[Functions (Module.finrank ℂ V)] TwistedWeyl V :=
  TensorProduct.lift (bil V)

theorem fwd_tmul (X : Backward V) (Y : Forward (Module.finrank ℂ V)) :
    fwd V (X ⊗ₜ Y) = nuT V (X ⊗ₜ Y) := by
  simp [fwd, bil]

set_option maxHeartbeats 1000000 in
theorem swapL (f1 f2 : Functions (Module.finrank ℂ V)) (X : Backward V)
    (Y : Forward (Module.finrank ℂ V)) :
    (f1 • X) ⊗ₜ[Functions (Module.finrank ℂ V)] (f2 • Y) = (f2 • X) ⊗ₜ (f1 • Y) := by
  have e1 : ∀ (f : Functions (Module.finrank ℂ V)) (X : Backward V)
      (Y : Forward (Module.finrank ℂ V)),
      (f • X) ⊗ₜ[Functions (Module.finrank ℂ V)] Y = f • (X ⊗ₜ[Functions (Module.finrank ℂ V)] Y) :=
    fun f X Y => (TensorProduct.mk (Functions (Module.finrank ℂ V)) (Backward V)
      (Forward (Module.finrank ℂ V))).map_smul₂ f X Y
  have e2 : ∀ (f : Functions (Module.finrank ℂ V)) (X : Backward V)
      (Y : Forward (Module.finrank ℂ V)),
      X ⊗ₜ[Functions (Module.finrank ℂ V)] (f • Y) = f • (X ⊗ₜ[Functions (Module.finrank ℂ V)] Y) :=
    fun f X Y => ((TensorProduct.mk (Functions (Module.finrank ℂ V)) (Backward V)
      (Forward (Module.finrank ℂ V))) X).map_smul f Y
  rw [e1, e2, e1, e2]
  exact (smul_smul f1 f2 _).trans ((congrArg (· • _) (mul_comm f1 f2)).trans (smul_smul f2 f1 _).symm)


noncomputable def B2 (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Backward V →ₗ[ℂ] Forward (Module.finrank ℂ V) →ₗ[ℂ]
      Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) :=
  LinearMap.mk₂ ℂ (fun X Y => X ⊗ₜ Y)
    (fun X1 X2 Y => add_tmul X1 X2 Y)
    (fun c X Y => (TensorProduct.smul_tmul' c X Y).symm)
    (fun X Y1 Y2 => tmul_add X Y1 Y2)
    (fun c X Y => TensorProduct.tmul_smul c X Y)

noncomputable def ginv (V : Type*) [AddCommGroup V] [Module ℂ V] :
    TwistedWeyl V →ₗ[ℂ]
      Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) :=
  TensorProduct.lift (B2 V) ∘ₗ
    TensorProduct.map
      (TensorProduct.map (TensorProduct.mk ℂ (Polynomials _) (Weyl (Module.finrank ℂ V))ᵐᵒᵖ 1)
        LinearMap.id)
      ((TensorProduct.mk ℂ (Weyl (Module.finrank ℂ V)) (Polynomials _)).flip 1) ∘ₗ
    (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ (TensorProduct.assoc ℂ _ _ _).toLinearMap

theorem ginv_tmul (w : Weyl (Module.finrank ℂ V)) (r : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ)
    (d : Determinant V) :
    ginv V ((w ⊗ₜ r) ⊗ₜ d) =
      (((1 : Polynomials _) ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d : Backward V) ⊗ₜ (w ⊗ₜ[ℂ] (1 : Polynomials _)) := by
  simp [ginv, B2]

set_option maxHeartbeats 1000000 in
theorem fwd_ginv (z : TwistedWeyl V) : fwd V (ginv V z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  | tmul zz d =>
  induction zz using TensorProduct.induction_on with
  | zero => rw [zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [add_tmul, LinearMap.map_add, LinearMap.map_add, hx, hy]
  | tmul w r =>
    rw [ginv_tmul, fwd_tmul, nuT_tmul, map_one, one_mul, map_one, one_mul]

set_option maxHeartbeats 2000000 in
theorem ginv_fwd_pure (a : Polynomials (Module.finrank ℂ V)) (r : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ)
    (d : Determinant V) (w : Weyl (Module.finrank ℂ V)) (b : Polynomials (Module.finrank ℂ V)) :
    ginv V (fwd V ((((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d : Backward V)) ⊗ₜ (w ⊗ₜ[ℂ] b))) =
      (((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d : Backward V)) ⊗ₜ (w ⊗ₜ[ℂ] b) := by
  rw [fwd_tmul, nuT_tmul, ginv_tmul]
  have h1 : (w ⊗ₜ[ℂ] b : Forward (Module.finrank ℂ V)) =
      ((1 : Polynomials _) ⊗ₜ[ℂ] b : Functions _) • (w ⊗ₜ[ℂ] (1 : Polynomials _)) := by
    rw [fw_smul_eq, fF_mul, map_one, one_mul, mul_one]
  have h2 : ((multiplyPolynomial _ a * w) ⊗ₜ[ℂ] (1 : Polynomials _) :
      Forward (Module.finrank ℂ V)) =
      (a ⊗ₜ[ℂ] (1 : Polynomials _) : Functions _) • (w ⊗ₜ[ℂ] (1 : Polynomials _)) := by
    rw [fw_smul_eq, fF_mul, one_mul]
  have h3 : (((1 : Polynomials _) ⊗ₜ[ℂ] (multiplyPolynomialOpposite _ b * r)) ⊗ₜ[ℂ] d :
      Backward V) =
      ((1 : Polynomials _) ⊗ₜ[ℂ] b : Functions _) • (((1 : Polynomials _) ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d) := by
    rw [TensorProduct.smul_tmul', bc_smul_eq, bF_mul, one_mul]
  have h4 : ((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d : Backward V) =
      (a ⊗ₜ[ℂ] (1 : Polynomials _) : Functions _) • (((1 : Polynomials _) ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d) := by
    rw [TensorProduct.smul_tmul', bc_smul_eq, bF_mul, mul_one, map_one, one_mul]
  rw [h3, h2, h4, h1]
  exact swapL _ _ _ _

set_option maxHeartbeats 1000000 in
theorem ginv_fwd (z : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V)) :
    ginv V (fwd V z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add x y hx hy => rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  | tmul X Y =>
  induction Y using TensorProduct.induction_on with
  | zero => rw [tmul_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add Y1 Y2 h1 h2 => rw [tmul_add, LinearMap.map_add, LinearMap.map_add, h1, h2]
  | tmul w b =>
  induction X using TensorProduct.induction_on with
  | zero => rw [zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
  | add X1 X2 h1 h2 => rw [add_tmul, LinearMap.map_add, LinearMap.map_add, h1, h2]
  | tmul u d =>
  induction u using TensorProduct.induction_on with
  | zero => rw [zero_tmul, zero_tmul, LinearMap.map_zero, LinearMap.map_zero]
  | add u1 u2 h1 h2 =>
    rw [add_tmul, add_tmul, LinearMap.map_add, LinearMap.map_add, h1, h2]
  | tmul a r => exact ginv_fwd_pure a r d w b

noncomputable def eIso (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V) ≃ₗ[Functions (Module.finrank ℂ V)]
      TwistedWeyl V :=
  { fwd V with
    invFun := ginv V
    left_inv := ginv_fwd
    right_inv := fwd_ginv }


theorem bA_tmul (q : Weyl (Module.finrank ℂ V)) (a : Polynomials (Module.finrank ℂ V))
    (r : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ) (d : Determinant V) :
    backwardAction q (((a ⊗ₜ[ℂ] r) ⊗ₜ[ℂ] d : Backward V)) =
      ((a ⊗ₜ[ℂ] (r * MulOpposite.op q)) ⊗ₜ[ℂ] d : Backward V) := by
  rw [backwardAction, TensorProduct.AlgebraTensorModule.map_tmul]
  show ((a ⊗ₜ[ℂ] r) * ((1 : Polynomials _) ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] d = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem fA_tmul {n : ℕ} (p w : Weyl n) (b : Polynomials n) :
    forwardAction n p (w ⊗ₜ[ℂ] b) = (w * p) ⊗ₜ[ℂ] b := by
  show (w ⊗ₜ[ℂ] b) * (p ⊗ₜ[ℂ] (1 : Polynomials n)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem pA_tmul (q p x : Weyl (Module.finrank ℂ V)) (y : (Weyl (Module.finrank ℂ V))ᵐᵒᵖ)
    (d : Determinant V) :
    productAction q p (((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] d : TwistedWeyl V)) =
      ((x * p) ⊗ₜ[ℂ] (y * MulOpposite.op q)) ⊗ₜ[ℂ] d := by
  rw [productAction, TensorProduct.AlgebraTensorModule.map_tmul]
  show ((x ⊗ₜ[ℂ] y) * (p ⊗ₜ[ℂ] MulOpposite.op q)) ⊗ₜ[ℂ] d = _
  rw [Algebra.TensorProduct.tmul_mul_tmul]

set_option maxHeartbeats 2000000 in
theorem equivProp (q p : Weyl (Module.finrank ℂ V))
    (z : Backward V ⊗[Functions (Module.finrank ℂ V)] Forward (Module.finrank ℂ V)) :
    eIso V (TensorProduct.map (backwardAction q) (forwardAction _ p) z) =
      productAction q p (eIso V z) := by
  show fwd V (TensorProduct.map (backwardAction q) (forwardAction _ p) z) =
      productAction q p (fwd V z)
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add, hx, hy]
  | tmul X Y =>
  rw [TensorProduct.map_tmul]
  induction Y using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, tmul_zero]
  | add Y1 Y2 h1 h2 => simp only [LinearMap.map_add, tmul_add, h1, h2]
  | tmul w b =>
  induction X using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, zero_tmul]
  | add X1 X2 h1 h2 => simp only [LinearMap.map_add, add_tmul, h1, h2]
  | tmul u d =>
  induction u using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, zero_tmul]
  | add u1 u2 h1 h2 => simp only [LinearMap.map_add, add_tmul, h1, h2]
  | tmul a r =>
    rw [bA_tmul, fA_tmul, fwd_tmul, fwd_tmul, nuT_tmul, nuT_tmul, pA_tmul, mul_assoc, mul_assoc]

end IsoPart

end OMA.P295356

theorem OMA.solution : type_of% @OMA.S_mo_295356.main := by
  intro V _ _ _ n
  exact ⟨OMA.P295356.torVanish V, OMA.P295356.eIso V,
    fun q p z => OMA.P295356.equivProp q p z⟩
