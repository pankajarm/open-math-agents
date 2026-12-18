import OMAStatements.S_mo_266307
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w1B
open OMA.S_mo_266307

theorem key_eq {K : Type} [Field K] [CharZero K] (s t a e f : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    let w := (s^2 * (a^2 - f) - e^2) / s^2 / t
    ((t + w)/2 - a)^2 - s^2 * ((t - w)/(2*s) + e / s^2)^2 + 2*a*((t + w)/2 - a)
      + 2*e*((t - w)/(2*s) + e / s^2) + f = 0 := by
  intro w
  simp only [w]
  field_simp
  ring

theorem sub_mem {K : Type} [Field K] [CharZero K] (D E F : S_mo_266307.Poly K) :
    parametrization D E F '' source D E F ⊆ chart D E F := by
  rintro _ ⟨⟨s, v, t⟩, ⟨hs, hd, ht⟩, rfl⟩
  refine ⟨pow_ne_zero 2 hs, hd, ?_⟩
  have := key_eq s t (valAt D (s^2) v) (valAt E (s^2) v) (valAt F (s^2) v) hs ht
  simpa [parametrization, disc] using this

theorem sup_mem {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (D E F : S_mo_266307.Poly K) :
    chart D E F ⊆ parametrization D E F '' source D E F := by
  rintro ⟨u, v, x, y⟩ ⟨hu, hd, heq⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hu hs.symm
  subst hs
  set a := valAt D (s^2) v
  set e := valAt E (s^2) v
  set f := valAt F (s^2) v
  have hdd : disc D E F (s^2) v = s^2 * (a^2 - f) - e^2 := rfl
  set X := x + a
  set Y := s*y - e/s
  have hprod : (X + Y) * (X - Y) = disc D E F (s^2) v / s^2 := by
    rw [hdd]; field_simp; simp only [X, Y]; field_simp; linear_combination (s^2) * heq
  have ht : X + Y ≠ 0 := by
    intro h; rw [h, zero_mul] at hprod
    exact hd ((div_eq_zero_iff.mp hprod.symm).resolve_right (pow_ne_zero 2 hs0))
  refine ⟨⟨s, v, X + Y⟩, ⟨hs0, hd, ht⟩, ?_⟩
  have hw : disc D E F (s^2) v / s^2 / (X + Y) = X - Y := by
    rw [← hprod]; field_simp
  simp only [parametrization, hw]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · simp only [X]; ring
  · simp only [Y]; field_simp; ring

theorem solution' : type_of% @OMA.S_mo_266307.main := by
  intro K _ _ _ D E F ⟨u, v, hu, hd⟩
  refine ⟨subset_antisymm (sub_mem D E F) (sup_mem D E F), ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hu hs.symm
  subst hs
  exact ⟨_, sub_mem D E F ⟨⟨s, v, 1⟩, ⟨hs0, hd, one_ne_zero⟩, rfl⟩⟩

end OMA.X244w1B

theorem OMA.solution : type_of% @OMA.S_mo_266307.main := OMA.X244w1B.solution'
