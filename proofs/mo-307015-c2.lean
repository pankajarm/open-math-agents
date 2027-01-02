import OMAStatements.S_mo_307015_c2
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Quotient

open OMA.S_mo_307015_c2

theorem OMA.solution : type_of% @OMA.S_mo_307015_c2.main := by
  intro k g _ _ _
  -- Restrict a one-cocycle to the zero-cocycles.
  have central (D : LieDerivation k g g) (x : H0 k g) : D x.val ∈ LieAlgebra.center k g := by
    intro y
    have h := D.apply_lie_eq_add y x.val
    rw [x.property y, map_zero, x.property (D y), add_zero] at h
    exact h.symm
  let act : LieDerivation k g g →ₗ[k] H0 k g →ₗ[k] H0 k g :=
    { toFun := fun D =>
        { toFun := fun x => ⟨D x.val, central D x⟩
          map_add' := fun x y => Subtype.ext (map_add D x.val y.val)
          map_smul' := fun r x => Subtype.ext (map_smul D r x.val) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext rfl }
  -- The action vanishes on coboundaries and therefore descends.
  let I := (LieDerivation.ad k g).idealRange
  have kills : I.toSubmodule ≤ LinearMap.ker act := by
    intro D hD
    obtain ⟨y, rfl⟩ := LieDerivation.mem_ad_idealRange_iff.mp hD
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change -⁅x.val, y⁆ = 0
    rw [lie_skew, x.property y]
  let ρ : H1 k g →ₗ[k] H0 k g →ₗ[k] H0 k g := I.toSubmodule.liftQ act kills
  have reps : Function.Surjective (classOf k g) := LieSubmodule.Quotient.surjective_mk' I
  refine ⟨ρ, fun _ _ => rfl, fun a b c => lie_lie a b c, ?_, ?_⟩
  · intro a b x
    obtain ⟨D, rfl⟩ := reps a
    obtain ⟨E, rfl⟩ := reps b
    exact Subtype.ext (LieDerivation.lie_apply D E x.val)
  intro hab hne
  -- The identity is a derivation precisely because the original bracket vanishes.
  let δ : LieDerivation k g g :=
    ⟨LinearMap.id, fun x y => by
      change ⁅x, y⁆ = ⁅x, y⁆ - ⁅y, x⁆
      rw [hab.trivial y x, sub_zero]⟩
  let u := classOf k g δ
  have acts (x : H0 k g) : ρ u x = x := Subtype.ext rfl
  have comm (a : H1 k g) : ⁅u, a⁆ = 0 := by
    obtain ⟨D, rfl⟩ := reps a
    have h : ⁅δ, D⁆ = 0 := by
      apply LieDerivation.ext
      intro x
      change D x - D x = 0
      exact sub_self _
    change classOf k g ⁅δ, D⁆ = 0
    exact congrArg (classOf k g) h
  obtain ⟨z, hz⟩ := exists_ne (0 : g)
  let v : H0 k g := ⟨z, fun x => hab.trivial x z⟩
  have hv : v ≠ 0 := fun h => hz (congrArg Subtype.val h)
  refine ⟨⟨u, ?_, acts, comm⟩, ?_, ?_⟩
  · intro hu
    apply hv
    rw [← acts v, hu, map_zero, LinearMap.zero_apply]
  · intro m hm
    have vanishes (x y : H0 k g) : m x y = 0 := by
      have h := hm u x y
      rw [acts, acts, acts] at h
      exact add_left_cancel (h.symm.trans (add_zero (m x y)).symm)
    refine ⟨vanishes, ?_⟩
    rintro ⟨e, he⟩
    exact hv ((he v).symm.trans (vanishes e v))
  · intro p hp x b
    have h := hp u x b
    rw [comm, acts, comm, map_zero, add_zero] at h
    exact h.symm
