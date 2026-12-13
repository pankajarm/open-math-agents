import OMAStatements.S_mo_442780
import Mathlib
-- Credit: @pankajarm

noncomputable def rotM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

theorem rotM_mul (a b : ℝ) : rotM a * rotM b = rotM (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rotM_zero : rotM 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM]

theorem rotM_pow (t : ℝ) (n : ℕ) : rotM t ^ n = rotM (n * t) := by
  induction n with
  | zero => simp [rotM_zero]
  | succ n ih => rw [pow_succ, ih, rotM_mul]; push_cast; ring_nf

theorem rotM_eq_one_iff (t : ℝ) : rotM t = 1 ↔ Real.cos t = 1 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa [rotM] using this
  · intro h
    have hs : Real.sin t = 0 := by
      have := Real.sin_sq_add_cos_sq t
      rw [h] at this
      nlinarith [sq_nonneg (Real.sin t)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotM, h, hs]

theorem periodic_iff_rat (θ : ℝ) :
    (∃ n : ℕ, 0 < n ∧ rotM (2 * θ) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [rotM_pow, rotM_eq_one_iff, Real.cos_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ℚ) / n, ?_⟩
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨q.den, q.den_pos, ?_⟩
    rw [rotM_pow, rotM_eq_one_iff, Real.cos_eq_one_iff]
    refine ⟨q.num, ?_⟩
    rw [hq]
    have : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (-(2:ℝ) * Real.pi) * this

theorem finite_iff_periodic (t : ℝ) :
    (Set.range (fun n : ℕ => rotM t ^ n)).Finite ↔ ∃ n : ℕ, 0 < n ∧ rotM t ^ n = 1 := by
  constructor
  · intro hf
    have : Finite (Set.range (fun n : ℕ => rotM t ^ n)) := hf
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => (⟨rotM t ^ n, n, rfl⟩ : Set.range (fun n : ℕ => rotM t ^ n)))
    have he' : rotM t ^ i = rotM t ^ j := congrArg Subtype.val he
    rw [rotM_pow, rotM_pow] at he'
    have key : ∀ a b : ℕ, a < b → rotM (a * t) = rotM (b * t) → rotM t ^ (b - a) = 1 := by
      intro a b hab h
      have e : rotM t ^ (b - a) = rotM (-(a * t)) * rotM (b * t) := by
        rw [rotM_pow, rotM_mul]
        congr 1
        rw [Nat.cast_sub hab.le]
        ring
      rw [e, ← h, rotM_mul, neg_add_cancel, rotM_zero]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, key i j h he'⟩
    · exact ⟨i - j, by omega, key j i h he'.symm⟩
  · rintro ⟨n, hn, h⟩
    apply (Set.finite_range (fun k : Fin n => rotM t ^ (k : ℕ))).subset
    rintro _ ⟨m, rfl⟩
    refine ⟨⟨m % n, Nat.mod_lt _ hn⟩, ?_⟩
    simp only
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, h, one_pow, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_442780.main := by
  intro θ R0 Rθ
  have hR0 : R0 = !![1, 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R0]
  have hRθ : Rθ = !![Real.cos (2 * θ), Real.sin (2 * θ); Real.sin (2 * θ), -Real.cos (2 * θ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Rθ]
  have hprod : Rθ * R0 = rotM (2 * θ) := by
    rw [hR0, hRθ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotM, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hR0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hRθ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  · rw [hprod, finite_iff_periodic, periodic_iff_rat]
  · rw [hprod, periodic_iff_rat]
