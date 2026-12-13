import OMAStatements.S_mo_454344
import Mathlib
-- Credit: @pankajarm

namespace X216W5C

variable (R I X : Type) [CommRing R] [AddCommGroup I] [Module R I]
  [AddCommGroup X] [Module R X] (f : I →ₗ[R] X)

noncomputable def gmap : (X × X) →ₗ[R] (X × (X ⧸ LinearMap.range f)) :=
  (LinearMap.fst R X X + LinearMap.snd R X X).prod
    ((LinearMap.range f).mkQ ∘ₗ LinearMap.snd R X X)

theorem gmap_apply (x₁ x₂ : X) :
    gmap R I X f (x₁, x₂) = (x₁ + x₂, (LinearMap.range f).mkQ x₂) := rfl

theorem gmap_surj : Function.Surjective (gmap R I X f) := by
  rintro ⟨y, z⟩
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f) z
  exact ⟨(y - w, w), by rw [gmap_apply]; simp⟩

theorem gmap_ker : OMA.S_mo_454344.pushoutRel R I X f = LinearMap.ker (gmap R I X f) := by
  ext ⟨x₁, x₂⟩
  simp only [OMA.S_mo_454344.pushoutRel, LinearMap.mem_range, LinearMap.mem_ker, gmap_apply,
    LinearMap.prod_apply, LinearMap.neg_apply, Prod.mk.injEq, Prod.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Function.prod, LinearMap.neg_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h1, h2⟩
    subst h1 h2
    exact ⟨by abel, ⟨-a, by simp⟩⟩
  · rintro ⟨h1, a, ha⟩
    refine ⟨-a, ?_, ?_⟩
    · rw [map_neg, ha]; exact (eq_neg_of_add_eq_zero_left h1).symm
    · rw [map_neg, neg_neg, ha]

end X216W5C

theorem OMA.solution : type_of% @OMA.S_mo_454344.main := by
  intro R I X _ _ _ _ _ f
  refine ⟨(Submodule.quotEquivOfEq _ _ (X216W5C.gmap_ker R I X f)).trans
    (LinearMap.quotKerEquivOfSurjective _ (X216W5C.gmap_surj R I X f)), ?_⟩
  intro x₁ x₂
  rfl
