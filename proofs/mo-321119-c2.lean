import OMAStatements.S_mo_321119_c2
import Mathlib

namespace W321119

/-- `ℝ / ℤ` and the unit circle, as a bijection turning addition into multiplication. -/
noncomputable def φ : AddCircle (1 : ℝ) ≃ Circle :=
  (AddCircle.homeomorphCircle (one_ne_zero)).toEquiv

theorem φ_apply (x : AddCircle (1 : ℝ)) : φ x = AddCircle.toCircle x :=
  AddCircle.homeomorphCircle_apply _ x

theorem φ_add (x y : AddCircle (1 : ℝ)) : φ (x + y) = φ x * φ y := by
  simp only [φ_apply, AddCircle.toCircle_add]

theorem φ_zero : φ 0 = 1 := by
  simp only [φ_apply, AddCircle.toCircle_zero]

theorem φ_symm_mul (a b : Circle) : φ.symm (a * b) = φ.symm a + φ.symm b := by
  apply φ.injective
  rw [φ_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A character with values in the circle, read in `ℝ / ℤ`. -/
noncomputable def toHom {G : Type} [AddCommGroup G] (ψ : AddChar G Circle) :
    G →+ AddCircle (1 : ℝ) where
  toFun x := φ.symm (ψ x)
  map_zero' := by
    rw [AddChar.map_zero_eq_one]
    apply φ.injective
    rw [Equiv.apply_symm_apply, φ_zero]
  map_add' x y := by rw [AddChar.map_add_eq_mul, φ_symm_mul]

/-- A homomorphism to `ℝ / ℤ`, read as a circle character. -/
noncomputable def ofHom {G : Type} [AddCommGroup G] (h : G →+ AddCircle (1 : ℝ)) :
    AddChar G Circle where
  toFun x := φ (h x)
  map_zero_eq_one' := by rw [map_zero, φ_zero]
  map_add_eq_mul' x y := by rw [map_add, φ_add]

/-- Characters of the quotient are the characters trivial on the subgroup. -/
noncomputable def descend {G : Type} [AddCommGroup G] (L : AddSubgroup G)
    (χ : {χ : AddChar G Circle // ∀ x ∈ L, χ x = 1}) : AddChar (G ⧸ L) Circle where
  toFun := fun q => Quotient.liftOn' q (fun x => χ.1 x) (by
    intro x y hxy
    have hm : -x + y ∈ L := QuotientAddGroup.leftRel_apply.mp hxy
    have h1 := χ.2 _ hm
    have : y = x + (-x + y) := by abel
    rw [this, AddChar.map_add_eq_mul, h1, mul_one])
  map_zero_eq_one' := AddChar.map_zero_eq_one χ.1
  map_add_eq_mul' a b := by
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact AddChar.map_add_eq_mul χ.1 _ _

end W321119

open W321119 in
theorem OMA.solution : type_of% @OMA.S_mo_321119_c2.main := by
  intro L' _ L hL
  refine ⟨?_, ?_⟩
  · -- `ℝ / ℤ` is divisible, hence injective: characters extend from `L` to `L'`
    intro ψ
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℝ))).extension_property_addMonoidHom
      L.subtype Subtype.val_injective (toHom ψ)
    refine ⟨ofHom h, AddChar.ext _ _ fun x => ?_⟩
    have hx : h (x : L') = toHom ψ x := by rw [← hh]; rfl
    change φ (h (x : L')) = ψ x
    rw [hx]
    exact Equiv.apply_symm_apply φ (ψ x)
  · -- the kernel is the character group of the finite quotient
    have : Finite (L' ⧸ L) := AddSubgroup.finite_quotient_of_finiteIndex
    let inc : AddChar (L' ⧸ L) Circle → {χ : AddChar L' Circle // ∀ x ∈ L, χ x = 1} :=
      fun ψ => ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' L), fun x hx => by
        simp [(QuotientAddGroup.eq_zero_iff x).mpr hx]⟩
    have hbij : Function.Bijective inc := by
      refine ⟨?_, ?_⟩
      · intro ψ₁ ψ₂ h
        refine AddChar.ext _ _ fun q => ?_
        induction q using QuotientAddGroup.induction_on with
        | H x =>
          have := congrArg (fun χ : {χ : AddChar L' Circle // ∀ x ∈ L, χ x = 1} => χ.1 x) h
          simpa [inc] using this
      · intro χ
        refine ⟨descend L χ, ?_⟩
        exact Subtype.ext (AddChar.ext _ _ fun x => rfl)
    rw [← Nat.card_eq_of_bijective inc hbij, AddSubgroup.index_eq_card,
      Nat.card_congr (AddChar.circleEquivComplex (α := L' ⧸ L)).toEquiv]
    have : Fintype (L' ⧸ L) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, AddChar.card_eq, Nat.card_eq_fintype_card]
