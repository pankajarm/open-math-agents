import OMAStatements.S_mo_85841
import Mathlib

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

theorem OMA.solution : type_of% @OMA.S_mo_85841.main := by
  intro D _ _ C J A _ _ test p b huniv hgen
  have key : ∀ (q : J ⟶ A) [IsMonHom q] (T : D), test T →
      ∃ φ : (T ⟶ J) →* (T ⟶ A), (∀ x, φ x = x ≫ q) ∧
        OMA.S_mo_85841.differences (b ≫ q) T = φ.range := by
    intro q _ T hT
    let φ : (T ⟶ J) →* (T ⟶ A) := MonoidHom.mk' (fun x => x ≫ q) (fun x y => MonObj.mul_comp x y q)
    refine ⟨φ, fun x => rfl, ?_⟩
    rw [MonoidHom.range_eq_map, ← hgen T hT]
    unfold OMA.S_mo_85841.differences
    rw [MonoidHom.map_closure, ← Set.range_comp]
    congr 2
    funext z
    change _ = φ ((z.1 ≫ b) / (z.2 ≫ b))
    rw [map_div]
    simp [φ, Category.assoc]
  constructor
  · rintro ⟨q, hq, hs⟩
    refine ⟨b ≫ q, fun T hT => ?_⟩
    obtain ⟨φ, hφ, he⟩ := key q T hT
    rw [he, MonoidHom.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hs T hT y
    exact ⟨x, by rw [hφ]; exact hx⟩
  · rintro ⟨f, hf⟩
    let c : C ⟶ A := toUnit C ≫ p ≫ f
    have h1 : p ≫ (f / c) = 1 := by
      rw [GrpObj.comp_div]
      have : p ≫ c = p ≫ f := by
        simp only [c]
        rw [← Category.assoc, toUnit_unique (p ≫ toUnit C) (𝟙 _), Category.id_comp]
      rw [this, div_self']
    obtain ⟨q, hq, hbq⟩ := huniv _ h1
    refine ⟨q, hq, fun T hT y => ?_⟩
    obtain ⟨φ, hφ, he⟩ := key q T hT
    have hd : OMA.S_mo_85841.differences (f / c) T = OMA.S_mo_85841.differences f T := by
      unfold OMA.S_mo_85841.differences
      congr 2
      funext z
      have hc : ∀ x : T ⟶ C, x ≫ c = toUnit T ≫ p ≫ f := by
        intro x
        simp only [c]
        rw [← Category.assoc, toUnit_unique (x ≫ toUnit C) (toUnit T)]
      rw [GrpObj.comp_div, GrpObj.comp_div, hc, hc, div_div_div_cancel_right]
    have : y ∈ φ.range := by
      rw [← he, hbq, hd, hf T hT]; trivial
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by change x ≫ q = y; rw [← hφ]; exact hx⟩
