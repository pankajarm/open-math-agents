import OMAStatements.S_arxiv_2610_28446_c2
import Mathlib

namespace P261028446
open OMA.S_arxiv_2610_28446_c2 CategoryTheory AlgebraicTopology Limits TopCat

abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The singular class of a point. -/
noncomputable def cls0 (X : TopCat.{0}) (x : X) : Q ⟶ (toSSet.obj X).homology Q 0 :=
  ((toSSet.obj X).chainComplex Q).liftCycles (k := (toSSet.obj X).ιChainComplex (toSSetObj₀Equiv.symm x)) 0
    (by simp) (by simp) ≫ ((toSSet.obj X).chainComplex Q).homologyπ 0

lemma cls0_iso (X : TopCat.{0}) (x : X) :
    cls0 X x ≫ ((toSSet.obj X).homology₀Iso Q ≪≫ (sigmaConst.obj Q).mapIso zerothHomotopyEquiv.toIso.symm).hom =
      Sigma.ι (fun _ : ZerothHomotopy X => Q) (.mk x) := by
  have h := SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom (toSSet.obj X) Q (toSSetObj₀Equiv.symm x)
  have : cls0 X x ≫ (SSet.homology₀Iso (toSSet.obj X) Q).hom =
      Sigma.ι (fun _ : (toSSet.obj X).π₀ => Q) (.mk (toSSetObj₀Equiv.symm x)) := by
    rw [← h, cls0, Category.assoc]
  rw [Iso.trans_hom, reassoc_of% this]
  simp

lemma cls0_nat (X Y : TopCat.{0}) (f : X ⟶ Y) (x : X) :
    cls0 X x ≫ SSet.homologyMap (toSSet.map f) Q 0 = cls0 Y (f x) := by
  rw [cls0, Category.assoc, SSet.homologyMap, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc, cls0]
  congr 2
  rw [SSet.ι_chainComplexMap_f]
  rfl

noncomputable def cls (X : TopCat.{0}) (x : X) : Q ⟶ H₀.obj X := cls0 X x

lemma cls_iso (X : TopCat.{0}) (x : X) :
    cls X x ≫ (singularHomology₀Iso X Q).hom = Sigma.ι (fun _ : ZerothHomotopy X => Q) (.mk x) := cls0_iso X x

lemma cls_nat (X Y : TopCat.{0}) (f : X ⟶ Y) (x : X) : cls X x ≫ H₀.map f = cls Y (f x) := cls0_nat X Y f x

noncomputable def sg (s : Bool) : ℚ := if s then 1 else -1

noncomputable def phi0 (X : TopCat.{0}) : (X × Bool →₀ ℚ) →ₗ[ℚ] H₀.obj X :=
  Finsupp.linearCombination ℚ fun p : X × Bool => sg p.2 • (cls X p.1).hom (1 : ℚ)

lemma cls_path (X : TopCat.{0}) (x y : X) (p : Path x y) : cls X x = cls X y := by
  rw [← cancel_mono (singularHomology₀Iso X Q).hom, cls_iso, cls_iso, ZerothHomotopy.sound p]

lemma phi0_rel (X : TopCat.{0}) : relations X ≤ LinearMap.ker (phi0 X) := by
  rw [relations, Submodule.span_le]
  rintro _ (⟨x, rfl⟩ | ⟨γ, rfl⟩)
  · simp [phi0, sg]
  · have := cls_path X (γ 0) (γ 1) ⟨γ, rfl, rfl⟩
    simp [phi0, sg, this]

noncomputable def phi (X : TopCat.{0}) : GH₀ X →ₗ[ℚ] H₀.obj X := (relations X).liftQ (phi0 X) (phi0_rel X)

lemma phi_pt (X : TopCat.{0}) (x : X) (s : Bool) : phi X (pointClass X x s) = sg s • (cls X x).hom (1 : ℚ) := by
  rw [pointClass, phi, Submodule.mkQ_apply, Submodule.liftQ_apply, phi0, Finsupp.linearCombination_single, one_smul]

lemma pt_false (X : TopCat.{0}) (x : X) : pointClass X x false = - pointClass X x true := by
  rw [eq_neg_iff_add_eq_zero, add_comm, pointClass, pointClass, ← map_add]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl ⟨x, rfl⟩))

lemma pt_path (X : TopCat.{0}) (x y : X) (p : Path x y) : pointClass X x true = pointClass X y true := by
  have h : pointClass X y true + pointClass X x false = 0 := by
    rw [pointClass, pointClass, ← map_add]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ⟨p.toContinuousMap, ?_⟩))
    simp
  rw [pt_false] at h
  exact (add_neg_eq_zero.1 h).symm

noncomputable def psi' (X : TopCat.{0}) : (∐ fun _ : ZerothHomotopy X => Q) ⟶ ModuleCat.of ℚ (GH₀ X) :=
  Sigma.desc fun c => ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (GH₀ X)
    (ZerothHomotopy.lift (fun x => pointClass X x true) (fun x y p => pt_path X x y p) c))

noncomputable def psi (X : TopCat.{0}) : H₀.obj X ⟶ ModuleCat.of ℚ (GH₀ X) :=
  (singularHomology₀Iso X Q).hom ≫ psi' X

lemma psi_cls (X : TopCat.{0}) (x : X) : (psi X).hom ((cls X x).hom (1 : ℚ)) = pointClass X x true := by
  have h : cls X x ≫ psi X = ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (GH₀ X) (pointClass X x true)) := by
    rw [psi, ← Category.assoc, cls_iso, psi', Sigma.ι_desc]
    rfl
  have h2 := congrArg (fun g => g.hom (1 : ℚ)) h
  simpa using h2

lemma psi_phi (X : TopCat.{0}) : (psi X).hom ∘ₗ phi X = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  rintro ⟨x, s⟩
  apply LinearMap.ext_ring
  change (psi X).hom (phi X (pointClass X x s)) = pointClass X x s
  rw [phi_pt, map_smul, psi_cls]
  cases s
  · simp [sg, pt_false]
  · simp [sg]

lemma phi_psi (X : TopCat.{0}) : phi X ∘ₗ (psi X).hom = LinearMap.id := by
  have h : psi X ≫ ModuleCat.ofHom (phi X) = 𝟙 _ := by
    rw [← cancel_epi (singularHomology₀Iso X Q).inv, psi, Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    refine Sigma.hom_ext _ _ fun c => ?_
    induction c with
    | mk x =>
      rw [← cls_iso, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Category.assoc _ (psi' X)]
      change cls X x ≫ psi X ≫ ModuleCat.ofHom (phi X) = cls X x
      ext
      change phi X ((psi X).hom ((cls X x).hom (1 : ℚ))) = (cls X x).hom (1 : ℚ)
      rw [psi_cls, phi_pt]
      simp [sg]
  exact congrArg ModuleCat.Hom.hom h

end P261028446

open P261028446 OMA.S_arxiv_2610_28446_c2 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446_c2.main := by
  refine ⟨fun X => LinearEquiv.ofLinear (phi X) (psi X).hom (phi_psi X) (psi_phi X), fun X Y f x s => ?_⟩
  change (H₀.map f).hom (phi X (pointClass X x s)) = phi Y (pointClass Y (f x) s)
  rw [phi_pt, phi_pt, map_smul, ← cls_nat X Y f x]
  rfl
