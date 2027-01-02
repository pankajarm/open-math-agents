import OMAStatements.S_mo_297156_c2
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

open CategoryTheory AlgebraicGeometry OMA.S_mo_297156_c2
namespace LogCharts

private lemma pushout (Q R A : Type) [CommMonoid Q] [CommRing R] [CommRing A]
    (φ : R →+* A) : UnitPushout Q R A φ := by
  intro M _ g v h
  let k : Q × Aˣ →* M :=
    ((g.comp (MonoidHom.inl Q Rˣ)).comp (MonoidHom.fst Q Aˣ)) *
      (v.comp (MonoidHom.snd Q Aˣ))
  have pair (m : Q) (u : Rˣ) : ((m,1) : Q × Rˣ) * (1,u) = (m,u) := by simp
  refine ⟨k,⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    rintro ⟨m,u⟩
    change g (m,1) * v (Units.map φ.toMonoidHom u) = g (m,u)
    rw [← h,← map_mul,pair]
  · intro u
    change g 1 * v u = v u
    rw [map_one,one_mul]
  · rintro l ⟨hl,hu⟩
    apply MonoidHom.ext
    rintro ⟨m,u⟩
    have e : l (m,1) = g (m,1) := by
      have h' := DFunLike.congr_fun hl (m,1)
      change l (m,Units.map φ.toMonoidHom 1) = g (m,1) at h'
      rwa [map_one] at h'
    change l (m,u) = g (m,1) * v u
    rw [← e,← hu,← map_mul]
    simp

end LogCharts

theorem OMA.solution : type_of% @OMA.S_mo_297156_c2.main := by
  intro P Q _ _ _ _ _ _ hp hq ψ hψ X Z S f j p _ _ hf
  subst f
  constructor
  · intro z R
    constructor
    · rintro ⟨a,u⟩
      by_cases h : a = 1 <;> simp [structureMap,h]
    · refine ⟨LogCharts.pushout _ _ _ _,?_⟩
      rintro ⟨a,u⟩
      by_cases h : a = 1
      · subst a
        simp [structureMap,change]
      · have no : ψ a ≠ 1 := fun he => h (hψ a he)
        simp [structureMap,change,no,h]
  · intro x φ
    refine ⟨?_,LogCharts.pushout _ _ _ φ,?_⟩
    · have bij : Function.Bijective φ.toMonoidHom :=
        ConcreteCategory.bijective_of_isIso (j.stalkMap x)
      have bu := Units.map_bijective bij
      constructor
      · rintro ⟨a,u⟩ ⟨b,v⟩ h
        have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        exact Prod.ext h₁ (bu.1 h₂)
      · rintro ⟨a,v⟩
        obtain ⟨u,hu⟩ := bu.2 v
        exact ⟨(a,u),Prod.ext rfl hu⟩
    · rw [Scheme.Hom.stalkMap_comp]
      apply MonoidHom.ext
      rintro ⟨a,u⟩
      rfl
