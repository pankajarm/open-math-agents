import OMAStatements.S_mo_470235
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_470235

open CategoryTheory CategoryTheory.Limits

section
variable {C : Type} [Category C] {X : C} [inst : ∀ T : C, Group (T ⟶ X)]

theorem aux_comp_one
    (H : ∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X), f ≫ (g * h) = (f ≫ g) * (f ≫ h))
    {T' T : C} (f : T' ⟶ T) : f ≫ (1 : T ⟶ X) = 1 := by
  have h := H T' T f 1 1
  rw [mul_one] at h
  have h2 : (f ≫ (1 : T ⟶ X)) * (f ≫ (1 : T ⟶ X)) = (f ≫ (1 : T ⟶ X)) * 1 := by
    rw [mul_one]; exact h.symm
  exact mul_left_cancel h2

theorem aux_comp_inv
    (H : ∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X), f ≫ (g * h) = (f ≫ g) * (f ≫ h))
    {T' T : C} (f : T' ⟶ T) (g : T ⟶ X) : f ≫ g⁻¹ = (f ≫ g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← H, inv_mul_cancel, aux_comp_one H]

end

theorem aux_clean {C : Type} [Category C] [HasBinaryProducts C] [HasTerminal C] {X : C}
    [inst : ∀ T : C, Group (T ⟶ X)]
    (H : ∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X), f ≫ (g * h) = (f ≫ g) * (f ≫ h)) :
      ∃! (mei : (X ⨯ X ⟶ X) × (⊤_ C ⟶ X) × (X ⟶ X)),
        (∀ (T : C) (g h : T ⟶ X), prod.lift g h ≫ mei.1 = g * h) ∧
        (∀ (T : C), terminal.from T ≫ mei.2.1 = 1) ∧
        (∀ (T : C) (g : T ⟶ X), g ≫ mei.2.2 = g⁻¹) ∧
        prod.map mei.1 (𝟙 X) ≫ mei.1 = (prod.associator X X X).hom ≫ prod.map (𝟙 X) mei.1 ≫ mei.1 ∧
        prod.lift (terminal.from X ≫ mei.2.1) (𝟙 X) ≫ mei.1 = 𝟙 X ∧
        prod.lift (𝟙 X) (terminal.from X ≫ mei.2.1) ≫ mei.1 = 𝟙 X ∧
        prod.lift mei.2.2 (𝟙 X) ≫ mei.1 = terminal.from X ≫ mei.2.1 ∧
        prod.lift (𝟙 X) mei.2.2 ≫ mei.1 = terminal.from X ≫ mei.2.1 := by
  have H1 : ∀ {T' T : C} (f : T' ⟶ T), f ≫ (1 : T ⟶ X) = 1 := fun f => aux_comp_one H f
  have HI : ∀ {T' T : C} (f : T' ⟶ T) (g : T ⟶ X), f ≫ g⁻¹ = (f ≫ g)⁻¹ :=
    fun f g => aux_comp_inv H f g
  refine ⟨((prod.fst : X ⨯ X ⟶ X) * prod.snd, (1 : ⊤_ C ⟶ X), (𝟙 X)⁻¹), ?_, ?_⟩
  have HM : ∀ {T : C} (k : T ⟶ X ⨯ X), k ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) =
      (k ≫ prod.fst) * (k ≫ prod.snd) := fun k => H _ _ k _ _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T g h
      rw [HM, prod.lift_fst, prod.lift_snd]
    · intro T
      exact H1 _
    · intro T g
      rw [HI, Category.comp_id]
    · show prod.map ((prod.fst : X ⨯ X ⟶ X) * prod.snd) (𝟙 X) ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd)
        = (prod.associator X X X).hom ≫ prod.map (𝟙 X) ((prod.fst : X ⨯ X ⟶ X) * prod.snd) ≫
          ((prod.fst : X ⨯ X ⟶ X) * prod.snd)
      rw [HM, HM, prod.map_fst, prod.map_snd, HM, prod.map_fst, prod.map_snd, Category.comp_id,
        Category.comp_id, HM, H, H, prod.associator_hom, prod.lift_fst, prod.lift_snd_assoc,
        prod.lift_snd_assoc, prod.lift_fst, prod.lift_snd, mul_assoc]
    · show prod.lift (terminal.from X ≫ 1) (𝟙 X) ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) = 𝟙 X
      rw [HM, prod.lift_fst, prod.lift_snd, H1, one_mul]
    · show prod.lift (𝟙 X) (terminal.from X ≫ 1) ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) = 𝟙 X
      rw [HM, prod.lift_fst, prod.lift_snd, H1, mul_one]
    · show prod.lift (𝟙 X)⁻¹ (𝟙 X) ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) = terminal.from X ≫ 1
      rw [HM, prod.lift_fst, prod.lift_snd, H1, inv_mul_cancel]
    · show prod.lift (𝟙 X) (𝟙 X)⁻¹ ≫ ((prod.fst : X ⨯ X ⟶ X) * prod.snd) = terminal.from X ≫ 1
      rw [HM, prod.lift_fst, prod.lift_snd, H1, mul_inv_cancel]
  · rintro ⟨m, e, inv⟩ ⟨hm, he, hi, -⟩
    simp only at hm he hi
    have hm' : m = (prod.fst : X ⨯ X ⟶ X) * prod.snd := by
      have := hm (X ⨯ X) prod.fst prod.snd
      simpa using this
    have he' : e = 1 := by
      have := he (⊤_ C)
      rwa [show terminal.from (⊤_ C) = 𝟙 _ from terminal.hom_ext _ _, Category.id_comp] at this
    have hi' : inv = (𝟙 X)⁻¹ := by
      have := hi X (𝟙 X)
      simpa using this
    rw [hm', he', hi']

theorem aux_all :
    ∀ (C : Type) [Category C] [HasBinaryProducts C] [HasTerminal C] (X : C)
      (instG : ∀ T : C, Group (T ⟶ X)),
      (∀ (T' T : C) (f : T' ⟶ T) (g h : T ⟶ X),
        f ≫ (@Mul.mul (T ⟶ X) (instG T).toMul g h) =
          @Mul.mul (T' ⟶ X) (instG T').toMul (f ≫ g) (f ≫ h)) →
      ∃! (mei : (X ⨯ X ⟶ X) × (⊤_ C ⟶ X) × (X ⟶ X)),
        let m := mei.1
        let e := mei.2.1
        let inv := mei.2.2
        (∀ (T : C) (g h : T ⟶ X),
          prod.lift g h ≫ m = @Mul.mul (T ⟶ X) (instG T).toMul g h) ∧
        (∀ (T : C), terminal.from T ≫ e = @One.one (T ⟶ X) (instG T).toOne) ∧
        (∀ (T : C) (g : T ⟶ X), g ≫ inv = @Inv.inv (T ⟶ X) (instG T).toInv g) ∧
        prod.map m (𝟙 X) ≫ m = (prod.associator X X X).hom ≫ prod.map (𝟙 X) m ≫ m ∧
        prod.lift (terminal.from X ≫ e) (𝟙 X) ≫ m = 𝟙 X ∧
        prod.lift (𝟙 X) (terminal.from X ≫ e) ≫ m = 𝟙 X ∧
        prod.lift inv (𝟙 X) ≫ m = terminal.from X ≫ e ∧
        prod.lift (𝟙 X) inv ≫ m = terminal.from X ≫ e := by
  intro C _ _ _ X instG H0
  exact @aux_clean C _ _ _ X instG H0

end OMA.S_mo_470235

theorem OMA.solution : type_of% @OMA.S_mo_470235.main := OMA.S_mo_470235.aux_all
