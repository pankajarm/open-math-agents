import OMAStatements.S_mo_171438_c2
import Mathlib.CategoryTheory.Action.Basic

open OMA.S_mo_171438_c2

open CategoryTheory

private theorem clockPow (n : ℕ) : tick ^ n = Multiplicative.ofAdd n := by
  change Multiplicative.ofAdd (n • (1 : ℕ)) = _
  simp

theorem OMA.solution : type_of% @OMA.S_mo_171438_c2.main := by
  intro C _
  refine ⟨?_,?_,?_⟩
  · intro S _
    refine ⟨Action.functorCategoryEquivalence C S,fun A => ⟨Iso.refl _,?_⟩⟩
    intro s
    change A.ρ s ≫ 𝟙 A.V = 𝟙 A.V ≫ A.ρ s
    rw [Category.comp_id,Category.id_comp]
  · intro X f
    let ρ : Time →* End X := {
      toFun := fun t => f ^ t.toAdd
      map_one' := pow_zero f
      map_mul' := fun a b => pow_add f a.toAdd b.toAdd }
    refine ⟨ρ,pow_one _,?_⟩
    intro σ h
    apply MonoidHom.ext
    intro t
    change σ (Multiplicative.ofAdd t.toAdd) = f ^ t.toAdd
    rw [← clockPow,map_pow,h]
  · intro A B u
    constructor
    · intro hu
      have comm : ∀ n : ℕ, A.ρ (tick^n) ≫ u = u ≫ B.ρ (tick^n) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ,map_mul,map_mul,End.mul_def,End.mul_def,
              Category.assoc,ih,← Category.assoc,hu,Category.assoc]
      have e (t : Time) : A.ρ t ≫ u = u ≫ B.ρ t := by
        have h := comm t.toAdd
        rw [clockPow] at h
        exact h
      exact ⟨⟨u,e⟩,rfl,fun v hv => Action.hom_ext _ _ hv⟩
    · rintro ⟨v,rfl,_⟩
      exact v.comm tick
