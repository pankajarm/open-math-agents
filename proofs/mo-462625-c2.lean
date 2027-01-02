import OMAStatements.S_mo_462625_c2

open scoped TensorProduct
open OMA.S_mo_462625_c2

namespace PuncturedDescent

private lemma sectionOnPuncture {A : Type} [CommRing A] (t : A) (J : Ideal A)
    (s : A ⧸ J →+* A) (hs : ∀ x, Ideal.Quotient.mk J (s x) = x)
    (ht : s (Ideal.Quotient.mk J t) = t)
    (B : Type) [CommRing B] [Algebra A B] [IsLocalization.Away t B] :
    let I := J.map (algebraMap A B)
    ∃ r : B ⧸ I →+* B, ∀ x, Ideal.Quotient.mk I (r x) = x := by
  let I := J.map (algebraMap A B)
  let g := (algebraMap A B).comp (s.comp (Ideal.Quotient.mk J))
  have hg : IsUnit (g t) := by
    change IsUnit (algebraMap A B (s (Ideal.Quotient.mk J t)))
    rw [ht]
    exact IsLocalization.Away.algebraMap_isUnit t
  let F : B →+* B := IsLocalization.Away.lift t hg
  have hF (a : A) : F (algebraMap A B a) = algebraMap A B (s (Ideal.Quotient.mk J a)) :=
    IsLocalization.Away.lift_eq t hg a
  have hk : I ≤ RingHom.ker F := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change F (algebraMap A B a) = 0
    rw [hF, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero, map_zero]
  have he : (Ideal.Quotient.mk I).comp F = Ideal.Quotient.mk I := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro a
    change Ideal.Quotient.mk I (F (algebraMap A B a)) = Ideal.Quotient.mk I (algebraMap A B a)
    rw [hF, Ideal.Quotient.eq, ← map_sub]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (hs (Ideal.Quotient.mk J a)))
  refine ⟨Ideal.Quotient.lift I F (fun _ hx => hk hx), ?_⟩
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he b

private lemma reduceBijective {B D E : Type} [CommRing B] [CommRing D] [CommRing E]
    [Algebra B D] [Algebra B E] [Algebra.Etale B D] (I : Ideal B) (hi : I ^ 2 = ⊥) :
    let K := B ⧸ I
    Function.Bijective (reduce K : (D →ₐ[B] E) → (K ⊗[B] D →ₐ[K] K ⊗[B] E)) := by
  let K := B ⧸ I
  let W := I.map (algebraMap B E)
  have hw : W ^ 2 = ⊥ := by
    unfold W
    rw [← Ideal.map_pow, hi, Ideal.map_bot]
  -- Identify the target reduction with a quotient by a square-zero ideal.
  -- Formal étaleness then lifts maps uniquely, and adjunction changes the base.
  let e := (Algebra.TensorProduct.quotIdealMapEquivQuotTensor E I).restrictScalars B
  let v := (AlgEquiv.refl : D ≃ₐ[B] D).arrowCongr e
  let u := AlgHom.liftEquiv B K D (K ⊗[B] E)
  have h := u.bijective.comp (v.bijective.comp (Algebra.FormallyEtale.comp_bijective B D W hw))
  have he : (reduce K : (D →ₐ[B] E) → (K ⊗[B] D →ₐ[K] K ⊗[B] E)) =
      u ∘ (v ∘ (Ideal.Quotient.mkₐ B W).comp) := by
    funext f
    apply u.symm.injective
    rw [Function.comp_apply, u.symm_apply_apply]
    apply AlgHom.ext
    intro d
    rfl
  exact (congrArg Function.Bijective he).mpr h

end PuncturedDescent

open PuncturedDescent

theorem OMA.solution : type_of% @OMA.S_mo_462625_c2.main := by
  intro A _ t J hJ s hs ht B _ _ _
  let I := J.map (algebraMap A B)
  let K := B ⧸ I
  have hi : I ^ 2 = ⊥ := by
    unfold I
    rw [← Ideal.map_pow, hJ, Ideal.map_bot]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · intro D _ _ _ _
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro E _ _ _ _
    exact reduceBijective I hi
  · obtain ⟨r, hr⟩ := sectionOnPuncture t J s hs ht B
    let : Algebra K B := r.toAlgebra
    let : IsScalarTower K B K :=
      IsScalarTower.of_algebraMap_eq (fun x => (hr x).symm)
    intro C _ _ _ _
    refine ⟨B ⊗[K] C, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    exact ⟨(Algebra.TensorProduct.cancelBaseChange K B K K C).trans
      (Algebra.TensorProduct.lid K C)⟩
  · intro L _ _ _ _ D _ _
    refine ⟨(AlgHom.liftEquiv B K D L).symm.bijective, ?_⟩
    intro E _ _ f g
    apply AlgHom.ext
    intro d
    rfl
