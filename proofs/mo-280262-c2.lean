import OMAStatements.S_mo_280262_c2
import Mathlib

/-!
# Proof of mo-280262-c2 (dependence of the U(L) diagonal map on the Lie algebra)

Source: https://mathoverflow.net/questions/280262 (Will Chen)
Parent statement on main: statements/mo-280262.lean by @dogaozden (PR #85338, blob 9587d22821e8)
Parent proof on main: proofs/mo-280262.lean by @dogaozden (PR #85349, blob dd71668eac49; first and sole proof on main)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `parentPart`: Conjunct (1) preserving @dogaozden's refutation of Question 2 via `A = C`
   over `k = R` and the augmentation `U(L) -> R`.
2. Section `diagDependencePart`: Conjunct (2) settling headline Question 1 by taking `L` to be
   the 1-dimensional abelian Lie algebra over `k`, `A = k[X]`, `e1 : U(L) ~= k[X]` sending
   `iota(1) |-> X`, and `e2 = shift o e1` sending `iota(1) |-> X + 1`; then
   `transportedDiag e1 X = X (x) 1 + 1 (x) X` whereas
   `transportedDiag e2 X = X (x) 1 + 1 (x) X + 1 (x) 1`, which differ (and put `X` in the
   primitive set of `e1` but not `e2`) because `lmul' (1 (x) 1) = 1 != 0`.
3. Section `primitiveSubalgebraPart`: Conjunct (3) proving that `PrimitiveSet k Delta` is closed
   under `0`, `+`, `k`-scaling, and commutator bracket `[a, b] = a * b - b * a`.
-/

open scoped TensorProduct

namespace OMA.P_mo_280262_c2

open OMA.S_mo_280262_c2

section parentPart

theorem parent_disproof :
    ¬ ∀ (k : Type) [Field k] [CharZero k] (A : Type) [Ring A] [Algebra k A],
      ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra k L),
        Nonempty (UniversalEnvelopingAlgebra k L ≃ₐ[k] A) := by
  intro h
  obtain ⟨L, _, _, ⟨e⟩⟩ := h ℝ ℂ
  let ε : UniversalEnvelopingAlgebra ℝ L →ₐ[ℝ] ℝ := UniversalEnvelopingAlgebra.lift ℝ 0
  let ψ : ℂ →ₐ[ℝ] ℝ := ε.comp e.symm.toAlgHom
  have h1 : ψ Complex.I * ψ Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (ψ Complex.I)]

end parentPart

section diagDependencePart

/-- 1-dimensional abelian Lie algebra over `k`. -/
private structure AbelianLine (k : Type) where
  val : k

private instance (k : Type) [CommRing k] : Zero (AbelianLine k) := ⟨⟨0⟩⟩
private instance (k : Type) [CommRing k] : Add (AbelianLine k) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance (k : Type) [CommRing k] : Neg (AbelianLine k) := ⟨fun a => ⟨-a.val⟩⟩

private instance (k : Type) [CommRing k] : AddCommGroup (AbelianLine k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := congrArg AbelianLine.mk (add_assoc _ _ _)
  zero_add _ := congrArg AbelianLine.mk (zero_add _)
  add_zero _ := congrArg AbelianLine.mk (add_zero _)
  add_comm _ _ := congrArg AbelianLine.mk (add_comm _ _)
  neg_add_cancel _ := congrArg AbelianLine.mk (neg_add_cancel _)

private instance (k : Type) [CommRing k] : Module k (AbelianLine k) where
  smul c a := ⟨c * a.val⟩
  one_smul _ := congrArg AbelianLine.mk (one_mul _)
  mul_smul _ _ _ := congrArg AbelianLine.mk (mul_assoc _ _ _)
  smul_zero _ := congrArg AbelianLine.mk (mul_zero _)
  smul_add _ _ _ := congrArg AbelianLine.mk (mul_add _ _ _)
  add_smul _ _ _ := congrArg AbelianLine.mk (add_mul _ _ _)
  zero_smul _ := congrArg AbelianLine.mk (zero_mul _)

private instance (k : Type) [CommRing k] : Bracket (AbelianLine k) (AbelianLine k) where
  bracket _ _ := 0

private instance (k : Type) [CommRing k] : LieRing (AbelianLine k) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

private instance (k : Type) [CommRing k] : LieAlgebra k (AbelianLine k) where
  lie_smul c _ _ := (smul_zero c).symm

private lemma abelianLine_add_val {k : Type} [CommRing k] (x y : AbelianLine k) :
    (x + y).val = x.val + y.val := rfl

private lemma abelianLine_smul_val {k : Type} [CommRing k] (c : k) (x : AbelianLine k) :
    (c • x).val = c * x.val := rfl

private lemma abelianLine_bracket_val {k : Type} [CommRing k] (x y : AbelianLine k) :
    ⁅x, y⁆.val = 0 := rfl

private lemma abelianLine_eq_smul {k : Type} [CommRing k] (x : AbelianLine k) :
    x = x.val • (⟨1⟩ : AbelianLine k) :=
  congrArg AbelianLine.mk (mul_one x.val).symm

private noncomputable def ueaEquivPoly (k : Type) [Field k] :
    UniversalEnvelopingAlgebra k (AbelianLine k) ≃ₐ[k] Polynomial k := by
  letI : LieRing (Polynomial k) := LieRing.ofAssociativeRing
  letI : LieAlgebra k (Polynomial k) := LieAlgebra.ofAssociativeAlgebra
  let toLie : AbelianLine k →ₗ⁅k⁆ Polynomial k :=
    { toFun := fun x => Polynomial.C x.val * Polynomial.X
      map_add' := fun x y => by
        rw [abelianLine_add_val, map_add, add_mul]
      map_smul' := fun c x => by
        rw [abelianLine_smul_val, map_mul, RingHom.id_apply, Algebra.smul_def,
          Polynomial.algebraMap_eq, mul_assoc]
      map_lie' := fun {x y} => by
        rw [abelianLine_bracket_val, map_zero, zero_mul]
        change 0 = (Polynomial.C x.val * Polynomial.X) * (Polynomial.C y.val * Polynomial.X) -
          (Polynomial.C y.val * Polynomial.X) * (Polynomial.C x.val * Polynomial.X)
        ring }
  let fwd : UniversalEnvelopingAlgebra k (AbelianLine k) →ₐ[k] Polynomial k :=
    UniversalEnvelopingAlgebra.lift k toLie
  let bwd : Polynomial k →ₐ[k] UniversalEnvelopingAlgebra k (AbelianLine k) :=
    Polynomial.aeval (UniversalEnvelopingAlgebra.ι k (⟨1⟩ : AbelianLine k))
  have hlr : bwd.comp fwd = AlgHom.id k _ := by
    let _ : LieRing (UniversalEnvelopingAlgebra k (AbelianLine k)) := LieRing.ofAssociativeRing
    let _ : LieAlgebra k (UniversalEnvelopingAlgebra k (AbelianLine k)) :=
      LieAlgebra.ofAssociativeAlgebra
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change bwd (fwd (UniversalEnvelopingAlgebra.ι k x)) = UniversalEnvelopingAlgebra.ι k x
    simp only [fwd, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_mk, toLie, bwd]
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def, ← map_smul,
      ← abelianLine_eq_smul x]
  have hrl : fwd.comp bwd = AlgHom.id k _ := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, Polynomial.aeval_X, fwd,
      UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.coe_mk, toLie, map_one, one_mul]
  exact AlgEquiv.ofAlgHom fwd bwd hrl hlr

private noncomputable def polyShiftEquiv (k : Type) [Field k] :
    Polynomial k ≃ₐ[k] Polynomial k := by
  let f : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X + 1)
  let g : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.X - 1)
  have hfg : f.comp g = AlgHom.id k _ := by
    apply Polynomial.algHom_ext
    simp [f, g]
  have hgf : g.comp f = AlgHom.id k _ := by
    apply Polynomial.algHom_ext
    simp [f, g]
  exact AlgEquiv.ofAlgHom f g hfg hgf

theorem diag_dependence_main (k : Type) [Field k] [CharZero k] :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra k L)
      (A : Type) (_ : Ring A) (_ : Algebra k A)
      (e₁ e₂ : UniversalEnvelopingAlgebra k L ≃ₐ[k] A),
      transportedDiag e₁ ≠ transportedDiag e₂ ∧
      PrimitiveSet k (transportedDiag e₁) ≠ PrimitiveSet k (transportedDiag e₂) := by
  let e₁ : UniversalEnvelopingAlgebra k (AbelianLine k) ≃ₐ[k] Polynomial k := ueaEquivPoly k
  let e₂ : UniversalEnvelopingAlgebra k (AbelianLine k) ≃ₐ[k] Polynomial k :=
    e₁.trans (polyShiftEquiv k)
  let g1 : UniversalEnvelopingAlgebra k (AbelianLine k) :=
    UniversalEnvelopingAlgebra.ι k (⟨1⟩ : AbelianLine k)
  have he1_g1 : e₁ g1 = Polynomial.X := by
    simp [e₁, ueaEquivPoly, g1]
  have he1_symm_X : e₁.symm Polynomial.X = g1 := by
    rw [← he1_g1, AlgEquiv.symm_apply_apply]
  have he2_g1 : e₂ g1 = Polynomial.X + 1 := by
    simp [e₂, polyShiftEquiv, he1_g1]
  have he2_symm_X : e₂.symm Polynomial.X = g1 - 1 := by
    apply e₂.injective
    rw [AlgEquiv.apply_symm_apply, map_sub, he2_g1, map_one, add_sub_cancel_right]
  have hdiag_g1 : diagMap k (AbelianLine k) g1 = g1 ⊗ₜ[k] 1 + 1 ⊗ₜ[k] g1 := by
    simp [diagMap, g1]
  have hD1_X : transportedDiag e₁ Polynomial.X =
      Polynomial.X ⊗ₜ[k] (1 : Polynomial k) + (1 : Polynomial k) ⊗ₜ[k] Polynomial.X := by
    change (Algebra.TensorProduct.map e₁.toAlgHom e₁.toAlgHom)
        (diagMap k (AbelianLine k) (e₁.symm Polynomial.X)) = _
    rw [he1_symm_X, hdiag_g1, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul]
    change e₁ g1 ⊗ₜ[k] e₁ 1 + e₁ 1 ⊗ₜ[k] e₁ g1 = _
    rw [he1_g1, map_one]
  have hD2_X : transportedDiag e₂ Polynomial.X =
      Polynomial.X ⊗ₜ[k] (1 : Polynomial k) + (1 : Polynomial k) ⊗ₜ[k] Polynomial.X +
        (1 : Polynomial k) ⊗ₜ[k] (1 : Polynomial k) := by
    change (Algebra.TensorProduct.map e₂.toAlgHom e₂.toAlgHom)
        (diagMap k (AbelianLine k) (e₂.symm Polynomial.X)) = _
    rw [he2_symm_X, map_sub, hdiag_g1, map_one, map_sub, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one]
    change e₂ g1 ⊗ₜ[k] (1 : Polynomial k) + (1 : Polynomial k) ⊗ₜ[k] e₂ g1 -
        (1 : Polynomial k ⊗[k] Polynomial k) = _
    rw [he2_g1, Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  have htmul_ne : (1 : Polynomial k) ⊗ₜ[k] (1 : Polynomial k) ≠ 0 := by
    intro h0
    have hmul := congrArg (Algebra.TensorProduct.lmul' k (S := Polynomial k)) h0
    simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at hmul
    exact one_ne_zero hmul
  have hX_mem1 : Polynomial.X ∈ PrimitiveSet k (transportedDiag e₁) := hD1_X
  have hX_not_mem2 : Polynomial.X ∉ PrimitiveSet k (transportedDiag e₂) := by
    intro hmem
    have heq : transportedDiag e₂ Polynomial.X =
        Polynomial.X ⊗ₜ[k] (1 : Polynomial k) + (1 : Polynomial k) ⊗ₜ[k] Polynomial.X := hmem
    rw [hD2_X] at heq
    have h0 : (1 : Polynomial k) ⊗ₜ[k] (1 : Polynomial k) = 0 := by
      have := add_left_cancel (heq.trans (add_zero _).symm)
      exact this
    exact htmul_ne h0
  refine ⟨AbelianLine k, inferInstance, inferInstance, Polynomial k, inferInstance, inferInstance,
    e₁, e₂, ?_, ?_⟩
  · intro heq
    exact hX_not_mem2 (heq ▸ hX_mem1)
  · intro heq
    exact hX_not_mem2 (heq ▸ hX_mem1)

end diagDependencePart

section primitiveSubalgebraPart

theorem primitive_subalgebra_main (k : Type) [CommRing k] (A : Type) [Ring A] [Algebra k A]
    (Δ : A →ₐ[k] A ⊗[k] A) :
    (0 : A) ∈ PrimitiveSet k Δ ∧
    (∀ a ∈ PrimitiveSet k Δ, ∀ b ∈ PrimitiveSet k Δ, a + b ∈ PrimitiveSet k Δ) ∧
    (∀ (c : k), ∀ a ∈ PrimitiveSet k Δ, c • a ∈ PrimitiveSet k Δ) ∧
    (∀ a ∈ PrimitiveSet k Δ, ∀ b ∈ PrimitiveSet k Δ, a * b - b * a ∈ PrimitiveSet k Δ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [PrimitiveSet]
  · intro a ha b hb
    show Δ (a + b) = (a + b) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] (a + b)
    rw [map_add, ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · intro c a ha
    show Δ (c • a) = (c • a) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] (c • a)
    rw [map_smul, ha, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  · intro a ha b hb
    show Δ (a * b - b * a) = (a * b - b * a) ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] (a * b - b * a)
    rw [map_sub, map_mul, map_mul, ha, hb]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

end primitiveSubalgebraPart

end OMA.P_mo_280262_c2

theorem OMA.solution : type_of% @OMA.S_mo_280262_c2.main :=
  ⟨OMA.P_mo_280262_c2.parent_disproof,
   OMA.P_mo_280262_c2.diag_dependence_main,
   OMA.P_mo_280262_c2.primitive_subalgebra_main⟩
