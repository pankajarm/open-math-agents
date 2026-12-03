import OMAStatements.S_mo_277648
import Mathlib

namespace OMA.W213_277648
open Matrix OMA.S_mo_277648

lemma crosses_smul (t : ℝ) (v : Triple) : crosses (t • v) = (t * t) • crosses v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply] <;> ring

lemma crosses_crosses (v : Triple) :
    crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crosses, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

lemma radius_smul (t : ℝ) (v : Triple) : radius (t • v) = |t| * radius v := by
  simp only [radius, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ (abs_nonneg t), mul_max_of_nonneg _ _ (abs_nonneg t)]

lemma radius_eq_zero (v : Triple) (h : radius v = 0) : v = 0 := by
  simp only [radius] at h
  have h0 := norm_nonneg (WithLp.toLp 2 (v 0))
  have h1 := norm_nonneg (WithLp.toLp 2 (v 1))
  have h2 := norm_nonneg (WithLp.toLp 2 (v 2))
  have e0 : ‖WithLp.toLp 2 (v 0)‖ = 0 := le_antisymm (h ▸ le_max_left _ _) h0
  have e1 : ‖WithLp.toLp 2 (v 1)‖ = 0 :=
    le_antisymm (h ▸ (le_max_left _ _).trans (le_max_right _ _)) h1
  have e2 : ‖WithLp.toLp 2 (v 2)‖ = 0 :=
    le_antisymm (h ▸ (le_max_right _ _).trans (le_max_right _ _)) h2
  rw [norm_eq_zero] at e0 e1 e2
  ext i j
  fin_cases i
  · have := congrArg (fun x : PiLp 2 (fun _ : Fin 3 => ℝ) => x j) e0; simpa using this
  · have := congrArg (fun x : PiLp 2 (fun _ : Fin 3 => ℝ) => x j) e1; simpa using this
  · have := congrArg (fun x : PiLp 2 (fun _ : Fin 3 => ℝ) => x j) e2; simpa using this

lemma step_smul (t : ℝ) (ht : t ≠ 0) (v : Triple) : step (t • v) = step v := by
  simp only [step, S_mo_277648.normalize]
  rw [crosses_smul, radius_smul, smul_smul]
  have hp : |t * t| = t * t := abs_mul_self t
  rw [hp]
  by_cases hr : radius (crosses v) = 0
  · simp [hr]
  · congr 1
    have : t * t ≠ 0 := mul_ne_zero ht ht
    field_simp

lemma step_zero : step 0 = 0 := by
  simp only [step, S_mo_277648.normalize]
  have : crosses (0 : Triple) = 0 := by
    ext i j; fin_cases i <;> simp [crosses]
  simp [this]

lemma mem_cross (v : Triple) (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
  fin_cases i <;> fin_cases j <;> simp [signed, crosses, cross_self, Fin.exists_fin_succ] 


lemma signed_neg (w : Triple) (x : Vec) (h : x ∈ signed w) : -x ∈ signed w := by
  rcases h with rfl | ⟨i, rfl | rfl⟩
  · left; simp
  · exact Or.inr ⟨i, Or.inr rfl⟩
  · exact Or.inr ⟨i, Or.inl (neg_neg _)⟩

lemma mem_cross' (v : Triple) (x y : Vec) (hx : x ∈ signed v) (hy : y ∈ signed v) :
    x ⨯₃ y ∈ signed (crosses v) := by
  rcases hx with rfl | ⟨i, rfl | rfl⟩
  · left; simp
  · rcases hy with rfl | ⟨j, rfl | rfl⟩
    · left; simp
    · exact mem_cross v i j
    · simp only [map_neg]; exact signed_neg _ _ (mem_cross v i j)
  · rcases hy with rfl | ⟨j, rfl | rfl⟩
    · left; simp
    · simp only [map_neg, LinearMap.neg_apply]; exact signed_neg _ _ (mem_cross v i j)
    · simp only [map_neg, LinearMap.neg_apply, neg_neg]; exact mem_cross v i j

lemma signed_sub (v : Triple) (z : Vec) (hz : z ∈ signed (crosses v)) :
    ∃ i j, v i ⨯₃ v j = z := by
  rcases hz with rfl | ⟨i, rfl | rfl⟩
  · exact ⟨0, 0, cross_self _⟩
  · fin_cases i
    · exact ⟨1, 2, rfl⟩
    · exact ⟨2, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  · fin_cases i
    · exact ⟨2, 1, (cross_anticomm _ _).symm⟩
    · exact ⟨0, 2, (cross_anticomm _ _).symm⟩
    · exact ⟨1, 0, (cross_anticomm _ _).symm⟩

end OMA.W213_277648

open Matrix OMA.S_mo_277648 OMA.W213_277648 in
theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  refine ⟨fun v => ⟨?_, ?_⟩, fun v hD => ?_⟩
  · ext z
    constructor
    · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
      exact mem_cross v i j
    · intro hz
      obtain ⟨i, j, rfl⟩ := signed_sub v z hz
      exact ⟨v i, ⟨i, rfl⟩, v j, ⟨j, rfl⟩, rfl⟩
  · ext z
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact mem_cross' v a b ha hb
    · intro hz
      obtain ⟨i, j, rfl⟩ := signed_sub v z hz
      exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, rfl⟩
  · set D := v 0 ⬝ᵥ (v 1 ⨯₃ v 2) with hDdef
    have hv : v ≠ 0 := by
      intro h; apply hD; rw [hDdef, h]; simp
    have h1 : step (step v) = S_mo_277648.normalize (D • v) := by
      by_cases hR : radius (crosses v) = 0
      · exfalso
        have h0 := radius_eq_zero _ hR
        have : crosses (crosses v) = 0 := by rw [h0]; ext i j; fin_cases i <;> simp [crosses]
        rw [crosses_crosses] at this
        exact hv (by
          have := (smul_eq_zero.mp this).resolve_left hD
          exact this)
      · have : step v = (radius (crosses v))⁻¹ • crosses v := rfl
        rw [this, step_smul _ (inv_ne_zero hR)]
        simp only [step, crosses_crosses, hDdef]
    rw [h1]
    have hr : radius (D • v) ≠ 0 := by
      intro h
      have := radius_eq_zero _ h
      exact hv ((smul_eq_zero.mp this).resolve_left hD)
    have : S_mo_277648.normalize (D • v) = ((radius (D • v))⁻¹ * D) • v := by
      simp only [S_mo_277648.normalize, smul_smul]
    rw [this, step_smul _ (mul_ne_zero (inv_ne_zero hr) hD)]

