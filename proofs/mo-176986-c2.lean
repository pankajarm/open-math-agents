import OMAStatements.S_mo_176986_c2
import Mathlib

namespace P176986
open OMA.S_mo_176986_c2 Polynomial IsLocalRing

variable {A B E : Type} [CommRing A] [CommRing B] [HenselianLocalRing B] [Algebra A B]
    [CommRing E] [Algebra A E]

lemma reduce_apply (φ : E →ₐ[A] B) (e : E) : reduce A B E φ e = residue B (φ e) := rfl

/-- Locally on the source, an etale algebra is standard etale. -/
lemma nbhd [Algebra.Etale A E] (χ : E →ₐ[A] ResidueField B) :
    ∃ g : E, χ g ≠ 0 ∧ Algebra.IsStandardEtale A (Localization.Away g) := by
  have : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨g, hg, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker χ)
  exact ⟨g, hg, h⟩

lemma ext_away {T : Type} [CommRing T] [Algebra A T] (g : E) (φ : E →ₐ[A] T) (h : IsUnit (φ g)) :
    ∃ ψ : Localization.Away g →ₐ[A] T, ∀ e, ψ (algebraMap E _ e) = φ e :=
  ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away g) (f := φ) g h, fun e => by
    simp⟩

lemma inj [Algebra.Etale A E] : Function.Injective (reduce A B E) := by
  intro φ₁ φ₂ h
  obtain ⟨g, hg, ⟨⟨P⟩⟩⟩ := nbhd (reduce A B E φ₁)
  have u1 : IsUnit (φ₁ g) := by
    rw [← residue_ne_zero_iff_isUnit]; exact hg
  have u2 : IsUnit (φ₂ g) := by
    rw [← residue_ne_zero_iff_isUnit]; rw [h] at hg; exact hg
  obtain ⟨ψ₁, h1⟩ := ext_away g φ₁ u1
  obtain ⟨ψ₂, h2⟩ := ext_away g φ₂ u2
  have hred : reduce A B _ ψ₁ = reduce A B _ ψ₂ := by
    apply IsLocalization.algHom_ext (W := Submonoid.powers g)
    refine AlgHom.ext fun e => ?_
    change residue B (ψ₁ (algebraMap E _ e)) = residue B (ψ₂ (algebraMap E _ e))
    rw [h1, h2]
    exact congr($h e)
  have key : ψ₁ = ψ₂ := by
    apply P.hom_ext
    have m1 := P.hasMap.map ψ₁
    have m2 := P.hasMap.map ψ₂
    have d1 := m1.isUnit_derivative_f
    have e1 := m1.1
    have e2 := m2.1
    rw [← eval_map_algebraMap] at d1 e1 e2
    rw [← derivative_map] at d1
    refine eq_of_eval_eq_zero_of_not_isUnit_sub e1 e2 ?_ d1
    rw [← residue_ne_zero_iff_isUnit, not_not, map_sub, sub_eq_zero]
    exact congr($hred P.x)
  ext e
  rw [← h1, ← h2, key]

lemma surj [Algebra.Etale A E] : Function.Surjective (reduce A B E) := by
  intro χ
  obtain ⟨g, hg, ⟨⟨P⟩⟩⟩ := nbhd χ
  obtain ⟨ψ, h1⟩ := ext_away g χ hg.isUnit
  obtain ⟨b, hb⟩ := residue_surjective (ψ P.x)
  have m := P.hasMap.map ψ
  have red : ∀ p : A[X], aeval (ψ P.x) p = residue B (aeval b p) := by
    intro p
    rw [← hb]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom A B (ResidueField B)) b p
  have hf : aeval b P.f ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, ← red]; exact m.1
  have hd : IsUnit (aeval b (derivative P.f)) := by
    rw [← residue_ne_zero_iff_isUnit, ← red]; exact m.isUnit_derivative_f.ne_zero
  rw [← eval_map_algebraMap] at hf hd
  rw [← derivative_map] at hd
  obtain ⟨a, ha, hab⟩ := HenselianLocalRing.is_henselian _ (P.monic_f.map _) b hf hd
  have hres : residue B a = residue B b := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact hab
  have red' : ∀ p : A[X], aeval (ψ P.x) p = residue B (aeval a p) := by
    intro p
    rw [← hb, ← hres]
    exact aeval_algHom_apply (IsScalarTower.toAlgHom A B (ResidueField B)) a p
  have hm : P.HasMap a := by
    refine ⟨?_, ?_⟩
    · rw [← eval_map_algebraMap]; exact ha
    · rw [← residue_ne_zero_iff_isUnit, ← red']; exact m.2.ne_zero
  let θ : Localization.Away g →ₐ[A] B := (P.lift a hm).comp P.equivRing.toAlgHom
  have hθ : reduce A B _ θ = ψ := by
    apply P.hom_ext
    rw [reduce_apply]
    have : θ P.x = a := by
      change P.lift a hm (P.equivRing P.x) = a
      rw [P.equivRing_x, StandardEtalePair.lift_X]
    rw [this, hres, hb]
  refine ⟨θ.comp (IsScalarTower.toAlgHom A E (Localization.Away g)), ?_⟩
  ext e
  rw [← h1, ← hθ]
  rfl

end P176986

theorem OMA.solution : type_of% @OMA.S_mo_176986_c2.main := by
  intro A B E _ _ _ _ _ _ _
  exact ⟨P176986.inj, P176986.surj⟩
