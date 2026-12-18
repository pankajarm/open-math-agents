import OMAStatements.S_mo_297275

open OMA.S_mo_297275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro hmain
  let w : List (Crossing 1) := [(0, true)]
  have hcross : CrossesOnce w := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [w, crossedPairs]
  have hsq : braidOf w ^ 2 = 1 := hmain 1 w hcross
  let φ : Braid 1 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ : Fin 1 => Multiplicative.ofAdd (1 : ℤ)) (by
      intro r hr
      cases hr with
      | commute i j h => omega
      | adjacent i j h => omega)
  have hφ : φ (braidOf w ^ 2) = 1 := by
    rw [hsq, map_one]
  have hval : φ (braidOf w ^ 2) = Multiplicative.ofAdd (2 : ℤ) := by
    simp only [w, braidOf, ite_true, mul_one, map_pow, φ, PresentedGroup.toGroup.of]
    rfl
  rw [hval] at hφ
  exact absurd (congrArg Multiplicative.toAdd hφ) (by decide)
