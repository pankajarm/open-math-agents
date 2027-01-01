import OMAStatements.S_mo_458416_c2
import Mathlib

namespace LocalIndec
open IsLocalRing

variable (A : Type) [CommRing A] [IsLocalRing A]

lemma smul_res {a : A} (ha : a ∈ maximalIdeal A) (z : A ⧸ maximalIdeal A) : a • z = 0 := by
  induction z using Submodule.Quotient.induction_on with
  | H r =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ ha

lemma unit_of_not_mem {r : A} (hr : r ∉ maximalIdeal A) : IsUnit r :=
  not_imp_comm.mp (fun h => IsLocalRing.mem_maximalIdeal r |>.mpr h) hr

lemma field_of_proj (h : Module.Projective A (A ⧸ maximalIdeal A)) : IsField A := by
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Submodule.mkQ (maximalIdeal A)) (LinearMap.id (R := A) (M := A ⧸ maximalIdeal A))
    (Submodule.mkQ_surjective _)
  set e : A := s (Submodule.Quotient.mk 1) with he
  have h1 : Submodule.Quotient.mk (p := maximalIdeal A) e = Submodule.Quotient.mk 1 := by
    have := congrFun (congrArg DFunLike.coe hs) (Submodule.Quotient.mk (p := maximalIdeal A) 1)
    simpa [he] using this
  have hu : IsUnit e := by
    refine unit_of_not_mem A fun hm => ?_
    rw [← Submodule.Quotient.mk_eq_zero] at hm
    rw [hm] at h1
    have : (1 : A) ∈ maximalIdeal A := by
      rw [← Submodule.Quotient.mk_eq_zero]; exact h1.symm
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  refine le_antisymm (fun a ha => ?_) bot_le
  have h2 : a * e = 0 := by
    have : a • s (Submodule.Quotient.mk 1) = s (a • Submodule.Quotient.mk (p := maximalIdeal A) 1) :=
      (s.map_smul a _).symm
    rw [smul_res A ha, map_zero] at this
    simpa [he, smul_eq_mul] using this
  exact (IsUnit.mul_left_eq_zero hu).mp h2

lemma field_of_inj (h : Module.Injective A (A ⧸ maximalIdeal A)) : IsField A := by
  haveI : Nontrivial (A ⧸ maximalIdeal A) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  refine le_antisymm (fun a ha => ?_) bot_le
  by_contra hane
  set L : A →ₗ[A] A := LinearMap.toSpanSingleton A A a with hL
  have hker : LinearMap.ker L ≤ maximalIdeal A := by
    intro r hr
    by_contra hm
    have h0 : r * a = 0 := by simpa [hL, LinearMap.toSpanSingleton_apply, smul_eq_mul] using hr
    exact hane ((IsUnit.mul_right_eq_zero (unit_of_not_mem A hm)).mp h0)
  set φ := L.quotKerEquivRange with hφ
  set ψ : (A ⧸ LinearMap.ker L) →ₗ[A] (A ⧸ maximalIdeal A) :=
    Submodule.mapQ _ _ LinearMap.id hker with hψ
  obtain ⟨H, hH⟩ := h.out (LinearMap.range L).subtype Subtype.val_injective (ψ ∘ₗ φ.symm.toLinearMap)
  have hmem : a ∈ LinearMap.range L := ⟨1, by simp [hL, LinearMap.toSpanSingleton_apply]⟩
  have key := hH ⟨a, hmem⟩
  have h1 : (ψ ∘ₗ φ.symm.toLinearMap) ⟨a, hmem⟩ = Submodule.Quotient.mk (p := maximalIdeal A) 1 := by
    have hφ1 : φ (Submodule.Quotient.mk (p := LinearMap.ker L) 1) = ⟨a, hmem⟩ := by
      apply Subtype.ext
      simp [hφ, LinearMap.quotKerEquivRange, hL, LinearMap.toSpanSingleton_apply]
      exact one_smul A a
    rw [LinearMap.comp_apply, show φ.symm.toLinearMap ⟨a, hmem⟩
      = Submodule.Quotient.mk (p := LinearMap.ker L) 1 from by
        rw [← hφ1]; simp]
    simp [hψ, Submodule.mapQ_apply]
  rw [h1] at key
  have h2 : H ((LinearMap.range L).subtype ⟨a, hmem⟩) = 0 := by
    have : H a = a • H 1 := by
      rw [← H.map_smul]; simp
    simpa [this, smul_res A ha] using this ▸ (by rw [smul_res A ha] : a • H 1 = (0 : A ⧸ maximalIdeal A))
  rw [h2] at key
  exact (Submodule.Quotient.mk_eq_zero _).mp key.symm |> fun hm =>
    (maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)

end LocalIndec

open LocalIndec IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_458416_c2.main := by
  intro A _ _
  haveI hnt : Nontrivial (A ⧸ maximalIdeal A) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
  refine ⟨⟨hnt, fun p q hpq => ?_⟩, fun h => h.elim (field_of_proj A) (field_of_inj A)⟩
  · by_cases hp : p = ⊥
    · exact Or.inl hp
    · right
      haveI hsimp : IsSimpleModule A (A ⧸ maximalIdeal A) :=
        (isSimpleModule_iff_quot_maximal ..).mpr ⟨maximalIdeal A, maximalIdeal.isMaximal A, ⟨LinearEquiv.refl _ _⟩⟩
      rcases (IsSimpleOrder.eq_bot_or_eq_top p : p = ⊥ ∨ p = ⊤) with h1 | h1
      · exact absurd h1 hp
      · rw [h1] at hpq
        exact disjoint_top.mp hpq.disjoint.symm
