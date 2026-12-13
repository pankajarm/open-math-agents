import OMAStatements.S_mo_303549
import Mathlib

open CategoryTheory CategoryTheory.Limits TopologicalSpace OMA.S_mo_303549

universe u

noncomputable def W19c_rd0 {X : TopCat.{u}} (K : X.Sheaf Coefficients.{u}) (A : Set X) :
    relativeCohomology A K 0 ≅
      (Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}).obj (relativeCoefficients A K) := by
  letI : (Sheaf.Γ (Opens.grothendieckTopology X) Coefficients.{u}).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (Functor.rightDerivedZeroIsoSelf _).app _

theorem W19c_relcoeff_univ (Y : TopCat.{u}) (G : Y.Sheaf Coefficients.{u}) :
    IsZero (relativeCoefficients (Set.univ : Set Y) G) := by
  let i : TopCat.of (Set.univ : Set Y) ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j : Y ⟶ TopCat.of (Set.univ : Set Y) :=
    TopCat.ofHom ⟨fun y => ⟨y, trivial⟩, by fun_prop⟩
  let e : (TopCat.of (Set.univ : Set Y)).Sheaf Coefficients.{u} ≌ Y.Sheaf Coefficients.{u} :=
    CategoryTheory.Equivalence.mk (TopCat.Sheaf.pushforward _ i) (TopCat.Sheaf.pushforward _ j)
      (NatIso.ofComponents (fun F => Iso.refl _) (fun _ => rfl))
      (NatIso.ofComponents (fun F => Iso.refl _) (fun _ => rfl))
  have : (TopCat.Sheaf.pushforward Coefficients.{u} i).IsEquivalence := e.isEquivalence_functor
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction Coefficients.{u} i
  have := adj.isEquivalence_left_of_isEquivalence_right
  have : IsIso adj.unit := inferInstance
  have : Mono (adj.unit.app G) := inferInstance
  exact isZero_kernel_of_mono _

theorem W19c_relcoh_univ (Y : TopCat.{u}) (G : Y.Sheaf Coefficients.{u}) :
    IsZero (relativeCohomology (Set.univ : Set Y) G 0) := by
  have h1 := (W19c_relcoeff_univ Y G).isTerminal
  have h2 := IsTerminal.isTerminalObj (Sheaf.Γ (Opens.grothendieckTopology Y) Coefficients.{u}) _ h1
  exact h2.isZero.of_iso (W19c_rd0 _ _)

theorem W19c_push_empty_zero (X : TopCat.{u})
    (H : (TopCat.of (∅ : Set X)).Sheaf Coefficients.{u}) :
    IsZero ((TopCat.Sheaf.pushforward Coefficients.{u}
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (∅ : Set X) ⟶ X)).obj H) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  apply IsZero.eq_of_src
  exact (TopCat.Sheaf.isTerminalOfEqEmpty H (U := (TopologicalSpace.Opens.map
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of (∅ : Set X) ⟶ X)).obj U.unop)
    (by ext x; exact absurd x.2 (Set.notMem_empty _))).isZero

noncomputable def W19c_relcoeff_empty (X : TopCat.{u}) (G : X.Sheaf Coefficients.{u}) :
    relativeCoefficients (∅ : Set X) G ≅ G := by
  dsimp only [relativeCoefficients]
  refine kernelIsoOfEq ?_ ≪≫ kernelZeroIsoSource
  exact (W19c_push_empty_zero X _).eq_of_tgt _ _

theorem W19c_Γ_const_nonzero :
    ¬ IsZero ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of PUnit.{u+1})) Coefficients.{u}).obj
      (constantComplex (TopCat.of PUnit.{u+1}))) := by
  intro hZ
  let P := TopCat.of PUnit.{u+1}
  let J := Opens.grothendieckTopology P
  let M : Coefficients.{u} := ModuleCat.of ComplexScalars.{u} ComplexScalars.{u}
  let adj := constantSheafΓAdj J Coefficients.{u}
  have hu : adj.unit.app M = 0 := hZ.eq_of_tgt _ _
  have hall : ∀ (H : Sheaf J Coefficients.{u}) (g : M ⟶ (Sheaf.Γ J Coefficients.{u}).obj H),
      g = 0 := by
    intro H g
    rw [← (adj.homEquiv M H).apply_symm_apply g, Adjunction.homEquiv_unit, hu, zero_comp]
  classical
  let H : Sheaf J Coefficients.{u} := skyscraperSheaf (PUnit.unit : P) M
  let φ : (Sheaf.Γ J Coefficients.{u}).obj H ≅ H.obj.obj (Opposite.op ⊤) :=
    (Sheaf.ΓNatIsoSheafSections J Coefficients.{u} isTerminalTop).app H
  have hM : (H.obj.obj (Opposite.op ⊤)) = M := by
    show (if (PUnit.unit : P) ∈ (⊤ : Opens P) then M else ⊤_ _) = M
    exact if_pos (by simp)
  let ψ : M ≅ (Sheaf.Γ J Coefficients.{u}).obj H := eqToIso hM.symm ≪≫ φ.symm
  have h0 := hall H ψ.hom
  have hMZ : IsZero M := by
    rw [IsZero.iff_id_eq_zero, ← ψ.hom_inv_id, h0, zero_comp]
  rw [ModuleCat.isZero_iff_subsingleton] at hMZ
  have h01 : (0 : ComplexScalars.{u}) ≠ 1 := zero_ne_one
  exact h01 (Subsingleton.elim _ _)

theorem W19c_relcoh_empty_nonzero :
    ¬ IsZero (relativeCohomology (∅ : Set (TopCat.of PUnit.{u+1}))
      (constantComplex (TopCat.of PUnit.{u+1})) 0) := by
  intro hZ
  apply W19c_Γ_const_nonzero.{u}
  exact hZ.of_iso ((Sheaf.Γ _ _).mapIso (W19c_relcoeff_empty _ _).symm ≪≫ (W19c_rd0 _ _).symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303549.main) := by
  intro h
  obtain ⟨E, hE2, hconv⟩ := h (TopCat.of PUnit) (TopCat.of PUnit) ∅ Set.univ isClosed_empty
    isClosed_univ (𝟙 _) (Set.mapsTo_empty _ _)
  obtain ⟨e1⟩ := hE2 0 0
  obtain ⟨F, -, hF0, hF1, hF⟩ := hconv 0
  obtain ⟨e2⟩ := hF 0 0 rfl
  have e3 := E.pageXIsoOfEq (0, 0) (((0:ℕ):ℤ) + ((0:ℕ):ℤ) + 2) 2
  have hZ : IsZero (ModuleCat.of ComplexScalars
      (F 0 ⧸ (F (0 + 1)).comap (F 0).subtype)) :=
    ((W19c_relcoh_univ _ _).of_iso e1).of_iso (e2.symm ≪≫ e3)
  apply W19c_relcoh_empty_nonzero
  rw [ModuleCat.isZero_iff_subsingleton] at hZ ⊢
  constructor
  intro x y
  have hx : x ∈ F 0 := by rw [hF0]; trivial
  have hy : y ∈ F 0 := by rw [hF0]; trivial
  have := Subsingleton.elim (Submodule.Quotient.mk (p := (F (0 + 1)).comap (F 0).subtype) ⟨x, hx⟩)
    (Submodule.Quotient.mk ⟨y, hy⟩)
  rw [Submodule.Quotient.eq, Submodule.mem_comap, hF1] at this
  simpa [sub_eq_zero] using this
