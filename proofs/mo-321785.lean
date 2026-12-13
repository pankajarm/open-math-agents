import OMAStatements.S_mo_321785
import Mathlib

-- Credit: @pankajarm


open CategoryTheory Limits

theorem x216h_not :
    ¬ PreservesColimit (parallelPair ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) 0)
      (forget (ModuleCat.{0} ℤ)) := by
  intro hP
  set M := ModuleCat.of ℤ ℤ
  set f : M ⟶ M := (2 : ℤ) • 𝟙 M
  have hc := isColimitOfPreserves (forget (ModuleCat.{0} ℤ)) (coequalizerIsCoequalizer f 0)
  have hc' := (isColimitMapCoconeCoforkEquiv (forget (ModuleCat.{0} ℤ))
    (coequalizer.condition f 0)) hc
  let k : (forget (ModuleCat.{0} ℤ)).obj M ⟶ Bool :=
    TypeCat.ofHom (X := (forget (ModuleCat.{0} ℤ)).obj M) (fun n => decide ((show ℤ from n) = 1))
  have hk : (forget (ModuleCat.{0} ℤ)).map f ≫ k = (forget (ModuleCat.{0} ℤ)).map 0 ≫ k := by
    refine ConcreteCategory.hom_ext _ _ fun n => ?_
    revert n
    show ∀ n : ℤ, decide ((2 : ℤ) • n = 1) = decide ((0 : ℤ) = 1)
    intro n
    rw [smul_eq_mul, decide_eq_decide]
    constructor <;> intro h <;> omega
  obtain ⟨l, hl⟩ := Cofork.IsColimit.desc' hc' k hk
  have hπ : (coequalizer.π f 0).hom 3 = (coequalizer.π f 0).hom 1 := by
    have h2 := congrArg (fun g => g.hom (1 : ℤ)) (coequalizer.condition f 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, map_zero] at h2
    have h3 : f.hom (1 : ℤ) = (2 : ℤ) := by
      show (2 : ℤ) • (1 : ℤ) = 2
      norm_num
    rw [h3] at h2
    have : (3 : ℤ) = 1 + 2 := by norm_num
    rw [this, map_add, h2, add_zero]
  have e3 := ConcreteCategory.congr_hom hl (3 : ℤ)
  have e1 := ConcreteCategory.congr_hom hl (1 : ℤ)
  simp only [Cofork.π_ofπ, types_comp_apply] at e3 e1
  have : k 3 = k 1 := by
    rw [← e3, ← e1]
    exact congrArg l hπ
  exact absurd this (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_321785.main :=
  ⟨fun _ _ => ⟨inferInstance, fun _ _ _ => inferInstance⟩,
    ⟨ModuleCat.of ℤ ℤ, (2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ), x216h_not⟩⟩
