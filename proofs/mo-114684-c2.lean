import OMAStatements.S_mo_114684_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Defs

open OMA.S_mo_114684_c2

theorem OMA.solution : type_of% @OMA.S_mo_114684_c2.main := by
  intro G A B T D E _ _ _ _ _ _ r s χ d e v w sur dr es hr hs normal sep
  let U : Subgroup A := {
    carrier := {x | ∃ g, χ g = 1 ∧ s g = 1 ∧ r g = x}
    one_mem' := ⟨1,map_one χ,map_one s,map_one r⟩
    mul_mem' := by
      rintro _ _ ⟨g,hg,sg,rfl⟩ ⟨h,hh,sh,rfl⟩
      exact ⟨g*h, by simp [hg,hh], by simp [sg,sh], map_mul r _ _⟩
    inv_mem' := by
      rintro _ ⟨g,hg,sg,rfl⟩
      exact ⟨g⁻¹,by simp [hg],by simp [sg],map_inv r _⟩ }
  have all : ∀ u, d u = 1 → u ∈ U := by
    apply normal U
    · rintro _ ⟨g,hg,_,rfl⟩
      rw [dr,hg,map_one]
    · intro x hx
      obtain ⟨g,hg,rfl⟩ := hr x hx
      rintro _ ⟨h,hh,sh,rfl⟩
      refine ⟨g*h*g⁻¹,by simp [hg,hh],by simp [sh],by simp⟩
    · obtain ⟨g,hg,x,hx,hx'⟩ := sep
      obtain ⟨h,hh,rfl⟩ := hr x hx
      refine ⟨r g * r h * (r g)⁻¹ * (r h)⁻¹,⟨g*h*g⁻¹*h⁻¹,by simp [hh],?_,by simp⟩,hx'⟩
      have eq := hg (s h) (by rw [es,hh,map_one])
      simp only [map_mul,map_inv,eq]
      simp [mul_assoc]
  intro t x y
  constructor
  · rintro ⟨g,rfl,rfl,rfl⟩
    exact ⟨dr g,es g⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨g,hg⟩ := sur t
    obtain ⟨h,hh,sh⟩ := hs (y * (s g)⁻¹) (by simp [hy,es,hg])
    have ht : χ (h*g) = t := by simp [hh,hg]
    have hs' : s (h*g) = y := by simp [sh]
    have hu := all (x * (r (h*g))⁻¹) (by rw [map_mul,map_inv,dr,ht,hx,mul_inv_cancel])
    obtain ⟨u,hχ,su,ru⟩ := hu
    refine ⟨u * (h*g),?_,?_,?_⟩
    · rw [map_mul,hχ,ht,one_mul]
    · rw [map_mul,ru,inv_mul_cancel_right]
    · rw [map_mul,su,hs',one_mul]
