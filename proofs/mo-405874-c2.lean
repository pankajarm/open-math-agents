import OMAStatements.S_mo_405874_c2

namespace Fibres405874

open OMA.S_mo_405874_c2 TensorProduct Module

noncomputable section

variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Algebra ℚ_[p] E]
  (A : Type) [CommRing A] [Algebra ℚ_[p] A]
  [Module.Finite ℚ_[p] A] [Algebra.Etale ℚ_[p] A]

omit [Algebra.Etale ℚ_[p] A] in
theorem finitePoints : Finite (Geom p E A) := by
  have : IsArtinianRing (E ⊗[ℚ_[p]] A) := isArtinian_of_tower E inferInstance
  infer_instance

omit [Module.Finite ℚ_[p] A] in
theorem forms (n : ℕ) : Subsingleton (⋀[A]^(n+1) (KaehlerDifferential ℚ_[p] A)) := by
  let T := (⋀[A]^(n+1) (KaehlerDifferential ℚ_[p] A))
  have h : (LinearMap.id : T →ₗ[A] T) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    exact (exteriorPower.ιMulti A (n+1)).map_coord_zero (m := m) 0 (Subsingleton.elim _ _)
  exact ⟨fun a b => (DFunLike.congr_fun h a).trans (DFunLike.congr_fun h b).symm⟩

variable [CharZero E] [IsSepClosed E]

def splitGeo : (E ⊗[ℚ_[p]] A) ≃ₐ[E] (Geom p E A → E) :=
  Algebra.FormallyEtale.equivPiOfIsSepClosed E _

def ratGeo : (E ⊗[ℚ] V p E A) ≃ₐ[E] (Geom p E A → E) := by
  classical
  have := finitePoints p E A
  letI := Fintype.ofFinite (Geom p E A)
  exact Algebra.TensorProduct.piScalarRight ℚ E E _

def comp : Comparison p E A := (ratGeo p E A).trans (splitGeo p E A).symm

theorem rank_eq : finrank ℚ (V p E A) = finrank ℚ_[p] A := by
  have h := (comp p E A).toLinearEquiv.finrank_eq
  simpa only [finrank_baseChange] using h

variable {A} {B : Type} [CommRing B] [Algebra ℚ_[p] B] [Module.Finite ℚ_[p] B]
  [Algebra.Etale ℚ_[p] B]

theorem natural (f : A →ₐ[ℚ_[p]] B) (z : E ⊗[ℚ] V p E A) :
    comp p E B (Algebra.TensorProduct.map (AlgHom.id E E) (pull p E f) z) =
    Algebra.TensorProduct.map (AlgHom.id E E) f (comp p E A z) := by
  apply (splitGeo p E B).injective
  ext t
  let h := Algebra.TensorProduct.map (AlgHom.id E E) f
  let s := PrimeSpectrum.comap h.toRingHom t
  have hs (x : E ⊗[ℚ_[p]] A) :
      splitGeo p E B (h x) t = splitGeo p E A x s :=
    (Algebra.FormallyEtale.equivPiOfIsSepClosed_comap h x t).symm
  rw [hs]
  simp only [comp, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x v =>
    rw [Algebra.TensorProduct.map_tmul]
    rfl

theorem faithful : Function.Injective (pull p E (A := A) (B := B)) := by
  intro f g h
  have e (z : E ⊗[ℚ_[p]] A) : Algebra.TensorProduct.map (AlgHom.id E E) f z =
      Algebra.TensorProduct.map (AlgHom.id E E) g z := by
    obtain ⟨z,rfl⟩ := (comp p E A).surjective z
    rw [← natural, ← natural, h]
  apply AlgHom.ext
  intro x
  apply Algebra.TensorProduct.includeRight_injective (A := E) (B := B)
    (algebraMap ℚ_[p] E).injective
  exact e (1 ⊗ₜ[ℚ_[p]] x)

end
end Fibres405874

namespace Fibres405874
open OMA.S_mo_405874_c2 TensorProduct Module
variable (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [Algebra ℚ_[p] E]
  {A B D : Type} [CommRing A] [Algebra ℚ_[p] A] [CommRing B] [Algebra ℚ_[p] B]
  [CommRing D] [Algebra ℚ_[p] D]

theorem identity : pull p E (AlgHom.id ℚ_[p] A) = AlgHom.id ℚ _ := by
  apply AlgHom.ext
  intro v
  funext t
  change v (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id E E)
    (AlgHom.id ℚ_[p] A)).toRingHom t) = v t
  rw [Algebra.TensorProduct.map_id]
  rfl

theorem compose (f : A →ₐ[ℚ_[p]] B) (g : B →ₐ[ℚ_[p]] D) :
    pull p E (g.comp f) = (pull p E g).comp (pull p E f) := by
  apply AlgHom.ext
  intro v
  funext t
  change v (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id E E)
    (g.comp f)).toRingHom t) = _
  rw [Algebra.TensorProduct.map_id_comp]
  rfl

variable {E} {F : Type} [Field F] [Algebra ℚ_[p] F]

theorem undo (e : E ≃ₐ[ℚ_[p]] F) (v : V p E A) :
    changeField p e.symm (changeField p e v) = v := by
  let h := Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℚ_[p] A)
  let j := Algebra.TensorProduct.map e.symm.toAlgHom (AlgHom.id ℚ_[p] A)
  have he : j.comp h = AlgHom.id ℚ_[p] _ := by
    apply AlgHom.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul x y =>
      change j (h (x ⊗ₜ[ℚ_[p]] y)) = x ⊗ₜ[ℚ_[p]] y
      simp only [j,h,Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply]
  funext t
  change v (PrimeSpectrum.comap (j.comp h).toRingHom t) = v t
  rw [he]
  rfl

theorem transport (f : A →ₐ[ℚ_[p]] B) (e : E ≃ₐ[ℚ_[p]] F) (v : V p E A) :
    changeField p e (pull p E f v) = pull p F f (changeField p e v) := by
  let h := Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℚ_[p] B)
  let k := Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℚ_[p] A)
  let u := Algebra.TensorProduct.map (AlgHom.id ℚ_[p] E) f
  let w := Algebra.TensorProduct.map (AlgHom.id ℚ_[p] F) f
  have he : h.comp u = w.comp k := by
    unfold h u w k
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
    rfl
  funext t
  change v (PrimeSpectrum.comap (h.comp u).toRingHom t) =
    v (PrimeSpectrum.comap (w.comp k).toRingHom t)
  rw [he]

variable (L : Type) [Field L] [Algebra ℚ_[p] L]

theorem right_faithful : Function.Injective (move p (L := L)) := by
  classical
  intro g h he
  let v : (L ≃ₐ[ℚ_[p]] L) → ℚ := fun t => if t = g then 1 else 0
  have a : v (1*g) = v (1*h) := congrFun (DFunLike.congr_fun he v) 1
  by_contra hn
  simp [v, Ne.symm hn] at a

end Fibres405874

open OMA.S_mo_405874_c2 Fibres405874

theorem OMA.solution : type_of% @OMA.S_mo_405874_c2.main := by
  intro p hp
  constructor
  · intro E _ _ _ _
    refine ⟨by intro A _ _ _ _; exact comp p E A, ?_⟩
    intro A _ _ _ _
    refine ⟨⟨finitePoints p E A, rank_eq p E A, fun _ => Subsingleton.elim _ _,
      forms p A⟩, identity p E, ?_⟩
    intro B _ _ _ _
    refine ⟨faithful p E, fun f => ⟨natural p E f, fun _ _ _ g => compose p E f g,
      fun _ _ _ e => ⟨undo p e, transport p f e⟩⟩⟩
  · intro L _ _ _ _
    refine ⟨?_, right_faithful p L, ?_, ?_⟩
    · let := Fintype.ofFinite (L ≃ₐ[ℚ_[p]] L)
      rw [Module.finrank_pi, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    · apply AlgHom.ext
      intro v
      funext t
      exact congrArg v (mul_one t)
    · intro g h
      apply AlgHom.ext
      intro v
      funext t
      exact congrArg v (mul_assoc t g h).symm
