import OMAStatements.S_mo_261621
import Mathlib

namespace OMA.W3010.mo261621

open CategoryTheory OMA.S_mo_261621
open scoped DirectSum TensorProduct

noncomputable section

abbrev PA : CoCubical ℝ := pointForms

lemma faceCoeff_pt {n : ℕ} (q : ℕ) (i : Fin (n + 1)) (e : Bool) (b : Coeff ℝ PA n q) :
    faceCoeff ℝ PA q i e b = b := by
  simp [faceCoeff, PA, pointForms]

lemma wedge_sub (n : ℕ) (s t : Wedge n 0) : s = t := by
  apply Subtype.ext
  rw [Finset.card_eq_zero.mp s.property, Finset.card_eq_zero.mp t.property]

/-- The form `x_0 * w` on the cube of one dimension more. -/
def lift (n : ℕ) (w : Forms ℝ n 0) : Forms ℝ (n + 1) 0 :=
  fun _ => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (w ⟨∅, Finset.card_empty⟩)

lemma face_lift (n : ℕ) (w : Forms ℝ n 0) (e : Bool) :
    faceForm ℝ 0 (0 : Fin (n + 1)) e (lift n w) = if e then w else 0 := by
  funext s
  have hs : s = ⟨∅, Finset.card_empty⟩ := wedge_sub n s _
  subst hs
  simp only [faceForm, lift, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_proj, Function.eval, AlgHom.toLinearMap_apply, faceEval, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
  rw [Fin.insertNth_apply_same]
  have hc : (Fin.insertNth (α := fun _ => MvPolynomial (Fin n) ℝ) (0 : Fin (n + 1))
      (if e then (1 : MvPolynomial (Fin n) ℝ) else 0) MvPolynomial.X) ∘ Fin.succ =
      MvPolynomial.X := by
    funext j
    simp
  rw [hc, MvPolynomial.aeval_X_left_apply]
  cases e <;> simp

lemma gen_mem (n : ℕ) (a : Grade 0) (w : Forms ℝ n a.val.1) (b : Coeff ℝ PA n a.val.2) :
    coendIn ℝ PA 0 n a (w ⊗ₜ[ℝ] b) ∈ coendRels ℝ PA 0 := by
  obtain ⟨⟨a1, a2⟩, ha⟩ := a
  have h1 : a1 = 0 := by simp at ha; omega
  have h2 : a2 = 0 := by simp at ha; omega
  subst h1 h2
  have r1 : coendIn ℝ PA 0 n ⟨(0, 0), ha⟩
      (faceForm ℝ _ (0 : Fin (n + 1)) true (lift n w) ⊗ₜ[ℝ] b) -
      coendIn ℝ PA 0 (n + 1) ⟨(0, 0), ha⟩
      (lift n w ⊗ₜ[ℝ] faceCoeff ℝ PA _ (0 : Fin (n + 1)) true b) ∈ coendRels ℝ PA 0 :=
    Submodule.subset_span (Or.inl ⟨n, ⟨(0, 0), ha⟩, 0, true, lift n w, b, rfl⟩)
  have r2 : coendIn ℝ PA 0 n ⟨(0, 0), ha⟩
      (faceForm ℝ _ (0 : Fin (n + 1)) false (lift n w) ⊗ₜ[ℝ] b) -
      coendIn ℝ PA 0 (n + 1) ⟨(0, 0), ha⟩
      (lift n w ⊗ₜ[ℝ] faceCoeff ℝ PA _ (0 : Fin (n + 1)) false b) ∈ coendRels ℝ PA 0 :=
    Submodule.subset_span (Or.inl ⟨n, ⟨(0, 0), ha⟩, 0, false, lift n w, b, rfl⟩)
  have r3 := Submodule.sub_mem _ r1 r2
  rw [face_lift, face_lift, faceCoeff_pt, faceCoeff_pt] at r3
  simp only [if_true, Bool.false_eq_true, if_false, TensorProduct.zero_tmul, map_zero,
    zero_sub, sub_neg_eq_add, sub_add_cancel] at r3
  exact r3

lemma all_mem (z : CoendFree ℝ PA 0) : z ∈ coendRels ℝ PA 0 := by
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of n t =>
    induction t using DirectSum.induction_on with
    | zero => simp
    | of a u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul w b =>
        have := gen_mem n a w b
        simpa [coendIn, DirectSum.lof_eq_of] using this
      | add u v hu hv =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hu hv
    | add u v hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  | add u v hu hv => exact Submodule.add_mem _ hu hv

lemma quot_zero {V : Type} [AddCommGroup V] [Module ℝ V] (Z B : Submodule ℝ V)
    (hZ : ∀ x : V, x ∈ B) (z : Z ⧸ B.comap Z.subtype) : z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact hZ _

lemma coendH_zero (z : CoendH ℝ PA 0) : z = 0 :=
  quot_zero (coendCycles ℝ PA 0) (coendBoundaries ℝ PA 0)
    (fun x => Submodule.mem_sup_left (all_mem x)) z

/-- A nonzero element of the degree zero coefficients. -/
def bb : Coeff ℝ PA 0 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of ℝ ℝ)).inv.hom (1 : ℝ)

lemma bb_ne : bb ≠ 0 := by
  intro h
  have h2 := congrArg
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 (ModuleCat.of ℝ ℝ)).hom.hom h
  simp only [bb, map_zero] at h2
  have h3 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
      (ModuleCat.of ℝ ℝ)).hom.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0
        (ModuleCat.of ℝ ℝ)).inv.hom (1 : ℝ)) = (1 : ℝ) := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  rw [h3] at h2
  exact one_ne_zero h2

lemma totalDiff_zero (V : ℕ → ℕ → ModuleCat.{0} ℝ) (r : ℕ) :
    totalDiff ℝ V (fun _ _ => 0) (fun _ _ => 0) r = 0 := by
  apply DirectSum.linearMap_ext
  intro a
  refine LinearMap.ext fun b => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, totalDiff, DirectSum.toModule_lof,
    LinearMap.add_apply, LinearMap.smul_apply]
  erw [LinearMap.comp_zero, LinearMap.comp_zero]
  simp

def x0 : Total ℝ (Coeff ℝ PA) 0 :=
  DirectSum.lof ℝ (Grade 0) (fun a => Coeff ℝ PA a.val.1 a.val.2) ⟨(0, 0), rfl⟩ bb

lemma x0_ne : x0 ≠ 0 := by
  intro h
  apply bb_ne
  apply DirectSum.of_injective (β := fun a : Grade 0 => Coeff ℝ PA a.val.1 a.val.2)
    (⟨(0, 0), rfl⟩ : Grade 0)
  rw [map_zero]
  simpa [x0, DirectSum.lof_eq_of] using h

lemma x0_cycle : x0 ∈ normCycles ℝ PA 0 := by
  refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
  · intro n q h
    omega
  · have hfz : ∀ (p q : ℕ), (∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val •
        (faceCoeff ℝ PA q i true - faceCoeff ℝ PA q i false)) = 0 := by
      intro p q
      apply Finset.sum_eq_zero
      intro i _
      have : faceCoeff ℝ PA q i true = faceCoeff ℝ PA q i false := by
        ext b
        rw [faceCoeff_pt, faceCoeff_pt]
      rw [this, sub_self, smul_zero]
    have hvz : ∀ (p q : ℕ), ((PA.obj ⟨p⟩).d q (q + 1)).hom = 0 := by
      intro p q
      have : (PA.obj ⟨p⟩).d q (q + 1) = 0 := HomologicalComplex.single_obj_d _ _ _ _ _
      rw [this, ModuleCat.hom_zero]
    have key : normDiff ℝ PA 0 =
        totalDiff ℝ (Coeff ℝ PA) (fun _ _ => 0) (fun _ _ => 0) 0 := by
      unfold normDiff
      congr 1
      funext p q
      exact hfz p q
    rw [key, totalDiff_zero]
    rfl

theorem aux : ¬ (∀ (k : Type) [Field k] [CharZero k] (A : CoCubical k) (r : ℕ),
      Nonempty (CoendH k A r ≃ₗ[k] NormH k A r)) := by
  intro h
  obtain ⟨e⟩ := h ℝ PA 0
  let y : NormH ℝ PA 0 := Submodule.Quotient.mk ⟨x0, x0_cycle⟩
  have hy : y ≠ 0 := by
    intro hy0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy0
    apply x0_ne
    simpa [normBoundaries] using hy0
  apply hy
  have h1 : e.symm y = 0 := coendH_zero _
  have h2 := congrArg e h1
  rw [LinearEquiv.apply_symm_apply, map_zero] at h2
  exact h2

end

end OMA.W3010.mo261621

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261621.main) := OMA.W3010.mo261621.aux
