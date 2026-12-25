import OMAStatements.S_mo_216391

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_216391.main := by
  intro R _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_216391.d, OMA.S_mo_216391.mul, derivative_mul]
  · intro u
    simp [OMA.S_mo_216391.d]
  · constructor
    · intro h n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨c, v, hv⟩ := h ((0 : R[X]), (X ^ m : R[X])) (by simp [OMA.S_mo_216391.d])
      have h2 := congrArg (fun w => (Prod.snd w).coeff m) hv
      simp [OMA.S_mo_216391.d, coeff_derivative] at h2
      exact isUnit_iff_exists_inv.mpr ⟨v.1.coeff (m+1), by rw [mul_comm]; push_cast; exact h2.symm⟩
    · intro h u hu
      simp only [OMA.S_mo_216391.d, Prod.ext_iff] at hu
      have hu2 : derivative u.1 = 0 := hu.2
      have hint : ∀ g : R[X], ∃ w : R[X], derivative w = g := by
        intro g
        induction g using Polynomial.induction_on' with
        | add p q hp hq =>
          obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
          exact ⟨a + b, by rw [derivative_add, ha, hb]⟩
        | monomial n a =>
          obtain ⟨w, hw⟩ := h (n+1) (by omega)
          refine ⟨monomial (n+1) (a * ↑w⁻¹), ?_⟩
          rw [derivative_monomial]
          simp only [Nat.add_sub_cancel]
          congr 1
          rw [mul_assoc, ← hw, Units.inv_mul, mul_one]
      obtain ⟨w, hw⟩ := hint u.2
      refine ⟨u.1.coeff 0, (w, 0), ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [OMA.S_mo_216391.d, Prod.fst_add, add_zero]
        ext k
        rcases k with _ | k
        · simp
        · have := congrArg (fun p => p.coeff k) hu2
          simp only [coeff_derivative, coeff_zero] at this
          obtain ⟨w', hw'⟩ := h (k+1) (by omega)
          rw [coeff_C]
          simp only [Nat.succ_ne_zero, if_false]
          have h3 : u.1.coeff (k+1) * ((k+1 : ℕ) : R) = 0 := by push_cast; exact this
          rw [← hw'] at h3
          exact (Units.mul_left_eq_zero w').mp h3
      · simp [OMA.S_mo_216391.d, hw]
  · intro p hp hpR hnt
    constructor
    · simp [OMA.S_mo_216391.d, derivative_X_pow, hpR]
    · rintro ⟨c, v, hv⟩
      have h1 := congrArg (fun w => (Prod.fst w).natDegree) hv
      simp [OMA.S_mo_216391.d] at h1
      exact hp.ne_zero h1
