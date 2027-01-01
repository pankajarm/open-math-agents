import OMAStatements.S_mo_389640_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389640_c2.main := by
  intro p p'
  refine ⟨?_, ?_⟩
  · by_cases hg : (Int.gcd p p' : ℤ) = 0
    · have h0 := Int.gcd_eq_zero_iff.mp (by exact_mod_cast hg)
      refine ⟨1, ?_⟩
      rw [hg, h0.1, h0.2]
      ext i; fin_cases i <;> simp
    · set g : ℤ := (Int.gcd p p' : ℤ) with hgdef
      obtain ⟨u, hu⟩ : g ∣ p := Int.gcd_dvd_left p p'
      obtain ⟨w, hw⟩ : g ∣ p' := Int.gcd_dvd_right p p'
      have hb : g = p * Int.gcdA p p' + p' * Int.gcdB p p' := Int.gcd_eq_gcd_ab p p'
      have hdet : Int.gcdA p p' * u + Int.gcdB p p' * w = 1 := by
        apply mul_left_cancel₀ hg
        rw [mul_one]
        linear_combination (-1 : ℤ) * hb - Int.gcdA p p' * hu - Int.gcdB p p' * hw
      refine ⟨⟨!![Int.gcdA p p', Int.gcdB p p'; -w, u], ?_⟩, ?_⟩
      · rw [Matrix.det_fin_two_of]; linarith
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hb]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hu, hw]; ring
  · intro M g hg0 h
    have h1 := congrFun h 0
    have h2 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1 h2
    have hd := M.2
    rw [Matrix.det_fin_two] at hd
    set a := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    set b := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    set c := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    set d := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    have ep : p = d * g := by
      rw [← h1]; linear_combination (-p) * hd - b * h2
    have ep' : p' = -c * g := by
      rw [← h1]; linear_combination (-p') * hd + a * h2
    have d1 : g ∣ (Int.gcd p p' : ℤ) :=
      Int.dvd_coe_gcd ⟨d, by rw [ep]; ring⟩ ⟨-c, by rw [ep']; ring⟩
    have d2 : (Int.gcd p p' : ℤ) ∣ g := by
      rw [← h1]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left p p') _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right p p') _)
    exact Int.dvd_antisymm hg0 (Int.natCast_nonneg _) d1 d2
