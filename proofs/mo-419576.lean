import OMAStatements.S_mo_419576
import Mathlib

universe v u

namespace OMA_H_S
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.MonoidalClosed
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] {R : C}

noncomputable def sg {M N : C} (f : M ⟶ (ihom N).obj R) : N ⟶ (ihom M).obj R :=
  curry ((β_ M N).hom ≫ uncurry f)

lemma sg_sg {M N : C} (f : M ⟶ (ihom N).obj R) : sg (sg f) = f := by
  unfold sg
  rw [uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]

lemma sg_left {M M' N : C} (g : M' ⟶ M) (f : M ⟶ (ihom N).obj R) :
    sg (g ≫ f) = sg f ≫ (pre g).app R := by
  apply uncurry_injective
  unfold sg
  rw [uncurry_pre_app, uncurry_curry, uncurry_curry, uncurry_natural_left,
    braiding_naturality_left_assoc]

lemma sg_right {M N N' : C} (h : N' ⟶ N) (f : M ⟶ (ihom N).obj R) :
    sg (f ≫ (pre h).app R) = h ≫ sg f := by
  apply uncurry_injective
  unfold sg
  rw [uncurry_curry, uncurry_pre_app, uncurry_natural_left, uncurry_curry,
    braiding_naturality_right_assoc]

lemma sg_one (N : C) : sg (𝟙 ((ihom N).obj R)) = curry ((β_ ((ihom N).obj R) N).hom ≫ (ihom.ev N).app R) := by
  unfold sg
  rw [uncurry_id_eq_ev]

lemma dm_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pre (f ≫ g)).app R = (pre g).app R ≫ (pre f).app R := by
  rw [pre_map]; rfl

lemma dm_id (X : C) : (pre (𝟙 X)).app R = 𝟙 ((ihom X).obj R) := by
  rw [pre_id]; rfl

lemma dm_iso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso ((pre f).app R) :=
  ⟨(pre (inv f)).app R, by rw [← dm_comp, IsIso.inv_hom_id, dm_id],
    by rw [← dm_comp, IsIso.hom_inv_id, dm_id]⟩

end OMA_H_S

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory CategoryTheory.MonoidalClosed OMA_H_S
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_419576.main := by
  refine ⟨?_, ?_⟩
  · intro C _ _ _ _ R D dualMap ev
    have h1 : ∀ {M N : C} (f : M ⟶ D N), sg f = ev N ≫ dualMap f := by
      intro M N f
      have := sg_left (R := R) f (𝟙 (D N))
      rw [Category.comp_id, sg_one] at this
      exact this
    have h2 : ∀ {M N : C} (h : N ⟶ M), sg (dualMap h) = h ≫ ev M := by
      intro M N h
      have := sg_right (R := R) h (𝟙 (D M))
      rw [Category.id_comp, sg_one] at this
      exact this
    have hb : ∀ {M N : C} (f : M ⟶ N), ev M ≫ dualMap (dualMap f) = f ≫ ev N := by
      intro M N f
      rw [← h1, h2]
    have hc : ∀ M : C, ev (D M) ≫ dualMap (ev M) = 𝟙 (D M) := by
      intro M
      rw [← h1]
      have e : sg (𝟙 (D M)) = ev M := sg_one M
      rw [← e]
      exact sg_sg (𝟙 (D M))
    have hd : ∀ M : C, IsIso (ev M) → IsIso (ev (D M)) := by
      intro M hM
      have : IsIso (dualMap (ev M)) := dm_iso (ev M)
      exact IsIso.of_isIso_fac_right (hc M)
    refine ⟨?_, hb, hc, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M N
      exact ⟨⟨sg, sg, sg_sg, sg_sg⟩⟩
    · intro M
      have a : IsIso (ev (D M)) → IsIso (dualMap (ev M)) := fun _ =>
        IsIso.of_isIso_fac_left (hc M)
      have b : IsIso (dualMap (ev M)) → IsIso (ev (D M)) := fun _ =>
        IsIso.of_isIso_fac_right (hc M)
      refine ⟨⟨a, b⟩, ⟨fun h => ?_, fun h => a ?_⟩⟩
      · have := b h
        infer_instance
      · have e : dualMap (ev M) ≫ ev (D M) = 𝟙 _ := by
          rw [← cancel_epi (ev (D M)), ← Category.assoc, hc, Category.id_comp, Category.comp_id]
        exact ⟨dualMap (ev M), hc M, e⟩
    · intro M N hM hN
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro f g h
        have := congrArg sg h
        rw [h2, h2] at this
        exact (cancel_mono (ev N)).1 this
      · intro h
        refine ⟨ev M ≫ dualMap h ≫ inv (ev N), ?_⟩
        have e : sg (dualMap (ev M ≫ dualMap h ≫ inv (ev N))) = sg h := by
          rw [h2, h1]; simp
        have := congrArg sg e
        rwa [sg_sg, sg_sg] at this
      · intro f hf
        have : IsIso (dualMap (dualMap f)) := dm_iso (dualMap f)
        have : IsIso (f ≫ ev N) := by
          rw [← hb]; infer_instance
        exact IsIso.of_isIso_comp_right f (ev N)
    · intro M
      refine ⟨hc (D M), ?_, ?_, ?_⟩
      · change (pre (dualMap (ev M))).app R ≫ (pre (ev (D M))).app R = _
        rw [← dm_comp, hc, dm_id]
      · change (pre (dualMap (dualMap (ev (D M))))).app R ≫ (pre (ev (D M))).app R =
          (pre (ev (D (D (D M))))).app R ≫ (pre (ev (D M))).app R
        rw [← dm_comp, ← dm_comp, hb]
      · intro h
        exact ⟨dm_iso (ev (D M)), hd _ h⟩
    · intro M N
      let i : ∀ Z : C, N ⊗ (M ⊗ Z) ≅ (M ⊗ N) ⊗ Z := fun Z =>
        (α_ N M Z).symm ≪≫ whiskerRightIso (β_ N M) Z
      have nat : ∀ {Z Z' : C} (f : Z ⟶ Z'), N ◁ (M ◁ f) ≫ (i Z').hom = (i Z).hom ≫ (M ⊗ N) ◁ f := by
        intro Z Z' f
        simp only [i, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange]
      refine ⟨Yoneda.ext _ _ (fun {Z} h => curry (curry ((i Z).hom ≫ uncurry h)))
        (fun {Z} h => curry ((i Z).inv ≫ uncurry (uncurry h))) ?_ ?_ ?_⟩
      · intro Z h
        simp
      · intro Z h
        simp
      · intro Z Z' f g
        rw [← curry_natural_left, ← curry_natural_left, uncurry_natural_left,
          ← Category.assoc, ← Category.assoc, nat]
    · refine ⟨Yoneda.ext _ _ (fun {Z} h => (λ_ Z).inv ≫ uncurry h)
        (fun {Z} h => curry ((λ_ Z).hom ≫ h)) ?_ ?_ ?_⟩
      · intro Z h
        simp
      · intro Z h
        simp
      · intro Z Z' f g
        rw [uncurry_natural_left, leftUnitor_inv_naturality_assoc]
    · intro mulR
      refine ⟨fun M N => curry (tensorμ M N (D M) (D N) ≫ ((ihom.ev M).app R ⊗ₘ (ihom.ev N).app R) ≫ mulR), ?_⟩
      intro M₁ M₂ N₁ N₂ f g
      have ed : ∀ {X Y : C} (f : X ⟶ Y), (𝟙 X ⊗ₘ dualMap f) ≫ (ihom.ev X).app R
          = (f ⊗ₘ 𝟙 (D Y)) ≫ (ihom.ev Y).app R := by
        intro X Y f
        rw [id_tensorHom, tensorHom_id]
        exact id_tensor_pre_app_comp_ev f R
      apply uncurry_injective
      change _ = uncurry (_ ≫ (pre (f ⊗ₘ g)).app R)
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry,
        ← id_tensorHom, ← tensorHom_id, ← id_tensorHom_id, ← id_tensorHom_id,
        tensorμ_natural_assoc, tensorμ_natural_assoc,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ed, ed]
  · intro k _ V
    refine ⟨Module.eval_apply_injective k, TensorProduct.dualDistrib k V V, ?_, ?_⟩
    · intro φ ψ v w
      exact TensorProduct.dualDistrib_apply φ ψ v w
    · intro hs
      let δ : (V ⊗[k] V) →ₗ[k] k := TensorProduct.lift
        (Finsupp.lsum k (fun i : ℕ => LinearMap.toSpanSingleton k (V →ₗ[k] k) (Finsupp.lapply i)))
      obtain ⟨t, ht⟩ := hs δ
      have fin : ∀ t, FiniteDimensional k (LinearMap.range
          (TensorProduct.curry (TensorProduct.dualDistrib k V V t))) := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero =>
          have e : TensorProduct.curry (TensorProduct.dualDistrib k V V 0) = 0 := by
            ext; simp
          rw [e, LinearMap.range_zero]; infer_instance
        | tmul φ ψ =>
          apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span k {ψ})
          rintro _ ⟨v, rfl⟩
          refine Submodule.mem_span_singleton.2 ⟨φ v, ?_⟩
          apply LinearMap.ext
          intro w
          simp [TensorProduct.dualDistrib_apply]
        | add a b ha hb =>
          apply Submodule.finiteDimensional_of_le (S₂ :=
            LinearMap.range (TensorProduct.curry (TensorProduct.dualDistrib k V V a)) ⊔
            LinearMap.range (TensorProduct.curry (TensorProduct.dualDistrib k V V b)))
          rintro _ ⟨v, rfl⟩
          have e : TensorProduct.curry (TensorProduct.dualDistrib k V V (a + b)) v =
              TensorProduct.curry (TensorProduct.dualDistrib k V V a) v +
              TensorProduct.curry (TensorProduct.dualDistrib k V V b) v := by
            apply LinearMap.ext; intro w; simp
          rw [e]
          exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
      have inj : Function.Injective (TensorProduct.curry δ) := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro v hv
        ext j
        have := LinearMap.congr_fun hv (Finsupp.single j 1)
        have e : δ (v ⊗ₜ[k] Finsupp.single j 1) = v j := by
          change (v.sum fun i => ⇑(LinearMap.toSpanSingleton k (V →ₗ[k] k) (Finsupp.lapply i)))
            (Finsupp.single j 1) = v j
          simp only [Finsupp.sum, Finset.sum_apply, LinearMap.sum_apply,
            LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
            Finsupp.lapply_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [Finsupp.lapply_apply, Finsupp.single_eq_same, mul_one]
          · intro b _ hb
            rw [Finsupp.lapply_apply, Finsupp.single_eq_of_ne hb, mul_zero]
          · intro h
            rw [Finsupp.notMem_support_iff.1 h, zero_mul]
        have h0 : δ (v ⊗ₜ[k] Finsupp.single j 1) = 0 := this
        rw [e] at h0
        exact h0
      have := fin t
      rw [ht] at this
      have : FiniteDimensional k V :=
        Module.Finite.equiv (LinearEquiv.ofInjective (TensorProduct.curry δ) inj).symm
      have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k V)
      exact not_finite ℕ
