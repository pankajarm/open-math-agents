import OMAStatements.S_mo_49479
import Mathlib
-- Credit: @pankajarm

def OMA.mo49479U {R : Type} [CommRing R] (a : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem OMA.mo49479U_coe {R : Type} [CommRing R] (a : R) :
    ((OMA.mo49479U a : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = !![1, a; 0, 1] := rfl

theorem OMA.mo49479U_mul {R : Type} [CommRing R] (a b : R) :
    OMA.mo49479U (a + b) = OMA.mo49479U a * OMA.mo49479U b := by
  apply Subtype.ext
  change !![1, a + b; 0, 1] = !![1, a; 0, 1] * !![1, b; 0, 1]
  rw [Matrix.mul_fin_two]
  simp [add_comm]

theorem OMA.mo49479U_zero {R : Type} [CommRing R] :
    OMA.mo49479U (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.mo49479U]

def OMA.mo49479Hom {G R : Type} [Group G] [CommRing R] (ψ : G → R)
    (h1 : ψ 1 = 0) (hm : ∀ g h : G, ψ (g * h) = ψ g + ψ h) :
    G →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun g := OMA.mo49479U (ψ g)
  map_one' := by rw [h1, OMA.mo49479U_zero]
  map_mul' g h := by rw [hm, OMA.mo49479U_mul]

theorem OMA.mo49479_entry {R : Type} [CommRing R] (a b : R)
    (h : (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1]) : a = b := by
  have := congrFun (congrFun h 0) 1
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_49479.main := by
  refine ⟨fun R _ => ?_, fun G R _ _ ψ => ⟨?_, ?_⟩⟩
  · let φ := OMA.mo49479Hom (G := Multiplicative R) (R := R) Multiplicative.toAdd
      (by simp) (fun g h => by simp)
    have hφ : ∀ a : R, (φ (Multiplicative.ofAdd a) : Matrix (Fin 2) (Fin 2) R)
        = !![1, a; 0, 1] := fun a => rfl
    refine ⟨φ, ?_, hφ, ?_⟩
    · intro x y hxy
      have h := congrArg (fun m : Matrix.SpecialLinearGroup (Fin 2) R =>
        (m : Matrix (Fin 2) (Fin 2) R)) hxy
      have hx : (φ x : Matrix (Fin 2) (Fin 2) R) = !![1, Multiplicative.toAdd x; 0, 1] := rfl
      have hy : (φ y : Matrix (Fin 2) (Fin 2) R) = !![1, Multiplicative.toAdd y; 0, 1] := rfl
      simp only [hx, hy] at h
      exact Multiplicative.toAdd.injective (OMA.mo49479_entry _ _ h)
    · intro a n
      rw [← map_pow, ← ofAdd_nsmul, hφ, nsmul_eq_mul]
  · rintro ⟨ρ, hρ⟩
    refine ⟨?_, fun g h => ?_⟩
    · have h := hρ 1
      rw [map_one, Matrix.SpecialLinearGroup.coe_one] at h
      have := congrFun (congrFun h 0) 1
      simpa using this.symm
    · have hgh := hρ (g * h)
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, hρ g, hρ h, Matrix.mul_fin_two] at hgh
      have := congrFun (congrFun hgh 0) 1
      simp at this
      rw [← this]; ring
  · rintro ⟨h1, hm⟩
    exact ⟨OMA.mo49479Hom ψ h1 hm, fun g => rfl⟩
