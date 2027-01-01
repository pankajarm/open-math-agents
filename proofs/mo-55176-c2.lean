import OMAStatements.S_mo_55176_c2
import Mathlib

namespace K67w7_55176
open OMA.S_mo_55176_c2

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra ℚ L]

private lemma trace_inj (r s : (K →ₐ[ℚ] L) → ℕ) (h : ∀ a, trace r a = trace s a) : r = s := by
  have : CharZero L := algebraRat.charZero L
  have hli := linearIndependent_algHom_toLinearMap ℚ K L
  rw [Fintype.linearIndependent_iff] at hli
  funext φ
  have h1 := hli (fun φ => (r φ : L) - s φ) (by
    ext a
    have := h a
    simp only [trace] at this
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, LinearMap.zero_apply]
    rw [this, sub_self]) φ
  exact_mod_cast sub_eq_zero.1 h1

private def act (g : L ≃ₐ[ℚ] L) : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] L) where
  toFun φ := g.toAlgHom.comp φ
  invFun φ := g.symm.toAlgHom.comp φ
  left_inv φ := by ext a; simp
  right_inv φ := by ext a; simp

private lemma map_trace (g : L ≃ₐ[ℚ] L) (r : (K →ₐ[ℚ] L) → ℕ) (a : K) :
    g (trace (fun φ => r (g.toAlgHom.comp φ)) a) = trace r a := by
  rw [trace, trace, map_sum, ← (act g).sum_comp (fun φ => (r φ : L) * φ a)]
  exact Finset.sum_congr rfl fun φ _ => by simp [act]

private lemma fix_iff (r : (K →ₐ[ℚ] L) → ℕ) (g : L ≃ₐ[ℚ] L) :
    (∀ x ∈ traceField r, g x = x) ↔ ∀ φ : K →ₐ[ℚ] L, r (g.toAlgHom.comp φ) = r φ := by
  constructor
  · intro h φ
    have h1 : (fun φ => r (g.toAlgHom.comp φ)) = r := by
      apply trace_inj
      intro a
      apply g.injective
      rw [map_trace, h _ (IntermediateField.subset_adjoin ℚ _ ⟨a, rfl⟩)]
    exact congrFun h1 φ
  · intro h x hx
    have h1 : (fun φ => r (g.toAlgHom.comp φ)) = r := funext h
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have := map_trace g r a
      rwa [h1] at this
    | algebraMap q => exact g.commutes q
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma trans [FiniteDimensional ℚ L] [IsGalois ℚ L] (φ ψ : K →ₐ[ℚ] L) :
    ∃ g : L ≃ₐ[ℚ] L, g.toAlgHom.comp φ = ψ := by
  letI : Algebra K L := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => (φ.commutes q).symm
  let χ : L →ₐ[ℚ] L := ψ.liftNormal L
  have hχ : Function.Bijective χ :=
    ⟨χ.injective, LinearMap.surjective_of_injective (f := χ.toLinearMap) χ.injective⟩
  refine ⟨AlgEquiv.ofBijective χ hχ, ?_⟩
  ext a
  exact ψ.liftNormal_commutes L a

end K67w7_55176

open OMA.S_mo_55176_c2 K67w7_55176 in
theorem OMA.solution : type_of% @OMA.S_mo_55176_c2.main := by
  intro K L _ _ _ _ _ _ r
  have hmem : ∀ g : L ≃ₐ[ℚ] L, g ∈ (traceField r).fixingSubgroup ↔
      ∀ φ : K →ₐ[ℚ] L, r (g.toAlgHom.comp φ) = r φ := fun g => by
    rw [← fix_iff, IntermediateField.mem_fixingSubgroup_iff]
  have hfix : ∀ x : L, x ∈ traceField r ↔
        ∀ g : L ≃ₐ[ℚ] L, (∀ φ : K →ₐ[ℚ] L, r (g.toAlgHom.comp φ) = r φ) → g x = x := by
    intro x
    constructor
    · intro hx g hg
      exact (fix_iff r g).2 hg x hx
    · intro h
      rw [← IsGalois.fixedField_fixingSubgroup (traceField r), IntermediateField.mem_fixedField_iff]
      exact fun g hg => h g ((hmem g).1 hg)
  have hcomp : ∀ (g h : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L),
      (g * h).toAlgHom.comp φ = g.toAlgHom.comp (h.toAlgHom.comp φ) := fun g h φ => rfl
  refine ⟨fix_iff r, hfix, ?_, ?_⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, Subgroup.index]
    let F : (L ≃ₐ[ℚ] L) → (K →ₐ[ℚ] L) → ℕ := fun g φ => r (g⁻¹.toAlgHom.comp φ)
    have hF : ∀ g h, F g = F h ↔ g⁻¹ * h ∈ (traceField r).fixingSubgroup := by
      intro g h
      rw [hmem]
      constructor
      · intro e φ
        have := congrFun e (h.toAlgHom.comp φ)
        simp only [F, ← hcomp, inv_mul_cancel] at this
        rw [this]; rfl
      · intro e
        funext φ
        have := e (h⁻¹.toAlgHom.comp φ)
        rw [← hcomp, mul_assoc, mul_inv_cancel, mul_one] at this
        exact this
    have hr : (Set.range fun (g : L ≃ₐ[ℚ] L) (φ : K →ₐ[ℚ] L) => r (g.toAlgHom.comp φ)) = Set.range F := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, by simp only [F, inv_inv]⟩
      · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, rfl⟩
    rw [hr]
    refine Nat.card_congr (Equiv.ofBijective
      (Quotient.lift (fun g => (⟨F g, g, rfl⟩ : Set.range F)) fun g h hgh => Subtype.ext
        ((hF g h).2 (QuotientGroup.leftRel_apply.1 hgh))) ⟨?_, ?_⟩)
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((hF g h).1 (congrArg Subtype.val hgh)))
    · rintro ⟨_, g, rfl⟩
      exact ⟨Quotient.mk _ g, rfl⟩
  · intro _ m hm
    constructor
    · intro hE φ
      obtain ⟨g, hg⟩ := trans φ (conjEmb φ)
      have := (fix_iff r g).1 (fun x hx => by
        rw [hE] at hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
        exact g.commutes q) φ
      rw [hg] at this
      exact this.symm
    · intro h
      rw [eq_bot_iff]
      intro x hx
      rw [IsGalois.mem_bot_iff_fixed]
      intro g
      refine (hfix x).1 hx g fun φ => ?_
      have h1 := hm φ
      have h2 := hm (g.toAlgHom.comp φ)
      rw [← h] at h1 h2
      omega
