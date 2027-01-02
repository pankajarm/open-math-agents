import OMAStatements.S_mo_515207_c2
import Mathlib

namespace P5_515207

open OMA.S_mo_515207_c2
open IntermediateField

theorem mem_iff {ι K : Type} [Field K] [NumberField K] (a : ι → K) (σ : K ≃ₐ[ℚ] K) :
    σ ∈ innerTwists a ↔ σ ∈ (squareField a).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have hle : squareField a ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
      unfold squareField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro τ hτ
      have h1 : τ ∈ innerTwists a := (Subgroup.zpowers_le.2 h) hτ
      rcases h1 i with h' | h' <;> simp [h']
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)
  · intro h i
    have := h (a i ^ 2) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    rw [map_pow] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this

theorem gal {ι K : Type} [Field K] [NumberField K] (a : ι → K)
    (h : IntermediateField.adjoin ℚ (Set.range a) = ⊤) : IsGalois (squareField a) K := by
  have htop : IntermediateField.adjoin (squareField a) (Set.range a) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ (Set.range a) := by rw [h]; trivial
    have hle : IntermediateField.adjoin ℚ (Set.range a) ≤
        (IntermediateField.adjoin (squareField a) (Set.range a)).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      exact IntermediateField.subset_adjoin _ _
    exact hle hx
  have hn : Normal (squareField a) K := by
    have key : ∀ x : K, IsIntegral (squareField a) x ∧
        ((minpoly (squareField a) x).map (algebraMap (squareField a) K)).Splits := by
      intro x
      have hi : IsIntegral (squareField a) x := Algebra.IsIntegral.isIntegral x
      refine ⟨hi, splits_of_mem_adjoin (S := Set.range a) _ _ ?_ (by rw [htop]; trivial)⟩
      rintro _ ⟨i, rfl⟩
      refine ⟨Algebra.IsIntegral.isIntegral _, ?_⟩
      let y : squareField a := ⟨a i ^ 2, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
      have hd : minpoly (squareField a) (a i) ∣ Polynomial.X ^ 2 - Polynomial.C y := by
        apply minpoly.dvd
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self _
      have hf : (Polynomial.X ^ 2 - Polynomial.C y).map (algebraMap (squareField a) K) =
          (Polynomial.X - Polynomial.C (a i)) * (Polynomial.X - Polynomial.C (-a i)) := by
        have : algebraMap (squareField a) K y = a i ^ 2 := rfl
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, this, map_neg,
          map_pow]
        ring
      refine Polynomial.Splits.of_dvd ?_ ?_ (Polynomial.map_dvd _ hd)
      · rw [hf]; exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
      · rw [hf]; exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    exact normal_iff.2 key
  exact ⟨⟩

theorem final : ∀ (ι K : Type) [Field K] [NumberField K] (a : ι → K),
    IntermediateField.adjoin ℚ (Set.range a) = ⊤ →
    IntermediateField.fixedField (innerTwists a) = squareField a ∧
    Nat.card (innerTwists a) = Module.finrank (squareField a) K ∧
    (∀ σ ∈ innerTwists a, σ * σ = 1) ∧
    (squareField a = ⊤ ↔ innerTwists a = ⊥) := by
  intro ι K _ _ a h
  have hG := gal a h
  have hΓ : innerTwists a = (squareField a).fixingSubgroup := Subgroup.ext (mem_iff a)
  have c2 : Nat.card (innerTwists a) = Module.finrank (squareField a) K := by
    rw [hΓ, Nat.card_congr (IntermediateField.fixingSubgroupEquiv (squareField a)).toEquiv]
    exact IsGalois.card_aut_eq_finrank _ _
  have c1 : IntermediateField.fixedField (innerTwists a) = squareField a := by
    apply le_antisymm
    · intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      have : x ∈ (⊥ : IntermediateField (squareField a) K) := by
        rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
        intro τ _
        have := hx (((IntermediateField.fixingSubgroupEquiv (squareField a)).symm τ : (squareField a).fixingSubgroup) : K ≃ₐ[ℚ] K)
          (by rw [hΓ]; exact Subtype.mem _)
        exact this
      obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 this
      rw [← hy]; exact y.2
    · rw [hΓ]; exact (IntermediateField.le_iff_le _ _).2 le_rfl
  refine ⟨c1, c2, ?_, ?_⟩
  · intro σ hσ
    have hle : IntermediateField.adjoin ℚ (Set.range a) ≤
        IntermediateField.fixedField (Subgroup.zpowers (σ * σ)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro τ hτ
      obtain ⟨n, rfl⟩ := hτ
      have h1 : (σ * σ) • a i = a i := by
        change σ (σ (a i)) = a i
        rcases hσ i with h' | h' <;> simp [h']
      exact (Subgroup.zpowers_le.2 (show σ * σ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) (a i) from h1)) ⟨n, rfl⟩
    ext x
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle (by rw [h]; trivial)) _ (Subgroup.mem_zpowers _)
  · constructor
    · intro ht; rw [hΓ, ht]; exact IntermediateField.fixingSubgroup_top
    · intro hb; rw [← c1, hb]; exact IntermediateField.fixedField_bot

end P5_515207

theorem OMA.solution : type_of% @OMA.S_mo_515207_c2.main := P5_515207.final
