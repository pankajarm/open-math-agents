import OMAStatements.S_arxiv_2309_05473_c2
import Mathlib

open Polynomial OMA.S_arxiv_2309_05473_c2

namespace WG01D

noncomputable def Q (m : ℕ) : ℚ[X] :=
  ∏ j ∈ Finset.range m, (C (m : ℚ) * X + C ((j : ℚ) + 1))

noncomputable def P {N : ℕ} (w : Fin N → ℕ) : ℚ[X] := ∏ i, Q (w i)

theorem lin_ne (m j : ℕ) (hm : 0 < m) : C (m : ℚ) * X + C ((j : ℚ) + 1) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.coeff · 1) h
  simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, coeff_zero] at this
  simp at this
  omega

theorem Q_ne (m : ℕ) (hm : 0 < m) : Q m ≠ 0 := by
  unfold Q
  rw [Finset.prod_ne_zero_iff]
  exact fun j _ => lin_ne m j hm

theorem Q_count (m : ℕ) (hm : 0 < m) : (Q m).roots.count (-1) = 1 := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold Q
  rw [roots_prod _ _ (Q_ne m hm), Multiset.count_bind]
  simp_rw [roots_C_mul_X_add_C _ hm', Multiset.count_singleton]
  rw [Finset.sum_map_val]
  rw [Finset.sum_eq_single (m - 1)]
  · rw [if_pos]
    have : ((m - 1 : ℕ) : ℚ) + 1 = m := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, inv_mul_cancel₀ hm']
  · intro j hj hne
    rw [if_neg]
    intro h
    have h2 : (j : ℚ) + 1 = m := by
      field_simp at h
      linarith
    have : j + 1 = m := by exact_mod_cast h2
    omega
  · intro h
    simp at h
    omega

theorem P_count {N : ℕ} (w : Fin N → ℕ) (hw : ∀ i, 0 < w i) : (P w).roots.count (-1) = N := by
  unfold P
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Q_ne (w i) (hw i)),
    Multiset.count_bind, Finset.sum_map_val]
  simp [Q_count _ (hw _)]

theorem eval_Q (m k : ℕ) : (Q m).eval (k : ℚ) = ((m * k + 1).ascFactorial m : ℚ) := by
  unfold Q
  rw [Polynomial.eval_prod, Nat.ascFactorial_eq_prod_range]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  simp; ring

theorem fact_step (n m : ℕ) : ((n + m).factorial : ℝ) = (n.factorial : ℝ) * ((n + 1).ascFactorial m : ℝ) := by
  rw [← Nat.factorial_mul_ascFactorial]; push_cast; ring

theorem c_mul {N : ℕ} (w : Fin N → ℕ) (hpos : 0 < ∑ i, w i) (k : ℕ) :
    c w (k * ∑ i, w i) = ((k * ∑ i, w i).factorial : ℝ) / ∏ i, ((w i * k).factorial : ℝ) := by
  unfold c
  rw [if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hpos]

theorem c_pos {N : ℕ} (w : Fin N → ℕ) (hpos : 0 < ∑ i, w i) (k : ℕ) :
    0 < c w (k * ∑ i, w i) := by
  rw [c_mul w hpos]
  apply div_pos (by exact_mod_cast Nat.factorial_pos _)
  exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

/-- The ratio identity: c((k+1)a) * B(k) = c(ka) * A(k). -/
theorem c_step {N : ℕ} (w : Fin N → ℕ) (hpos : 0 < ∑ i, w i) (k : ℕ) :
    c w ((k + 1) * ∑ i, w i) * (((P w).eval (k : ℚ) : ℚ) : ℝ) =
      c w (k * ∑ i, w i) * (((k * ∑ i, w i) + 1).ascFactorial (∑ i, w i) : ℝ) := by
  rw [c_mul w hpos, c_mul w hpos]
  have hP : (((P w).eval (k : ℚ) : ℚ) : ℝ) = ∏ i, ((w i * k + 1).ascFactorial (w i) : ℝ) := by
    unfold P
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [eval_Q]; push_cast; ring
  rw [hP]
  have e1 : (k + 1) * ∑ i, w i = k * ∑ i, w i + ∑ i, w i := by ring
  rw [e1, fact_step]
  have e2 : ∀ i, w i * (k + 1) = w i * k + w i := fun i => by ring
  simp_rw [e2, fact_step]
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ i, ((w i * k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (∏ i, ((w i * k + 1).ascFactorial (w i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  field_simp

theorem c_ne_iff {N : ℕ} (w : Fin N → ℕ) (d : ℕ) (hpos : 0 < ∑ i, w i) :
    c w d ≠ 0 ↔ (∑ i, w i) ∣ d := by
  constructor
  · intro h
    by_contra h'
    exact h (by unfold c; rw [if_neg h'])
  · rintro ⟨k, rfl⟩
    rw [mul_comm]
    exact (c_pos w hpos k).ne'

end WG01D

open WG01D

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_05473_c2.main := by
  intro N M w v hw hv hc
  -- the sums of the weights
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rcases Nat.eq_zero_or_pos M with hM | hM
    · exact hM.symm
    · exfalso
      have hvpos : 0 < ∑ i, v i :=
        Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      have h1 := (c_pos v hvpos 1)
      rw [← hc] at h1
      have h0 : c w (1 * ∑ i, v i) = 0 := by
        unfold c
        rw [if_neg]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_dvd_iff]
        omega
      linarith
  · have hwpos : 0 < ∑ i, w i :=
      Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    rcases Nat.eq_zero_or_pos M with hM | hM
    · exfalso
      subst hM
      have h1 := (c_pos w hwpos 1)
      rw [hc] at h1
      have h0 : c v (1 * ∑ i, w i) = 0 := by
        unfold c
        rw [if_neg]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_dvd_iff]
        omega
      linarith
    have hvpos : 0 < ∑ i, v i :=
      Finset.sum_pos (fun i _ => hv i) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have ha : ∑ i, w i = ∑ i, v i := by
      apply Nat.dvd_antisymm
      · rw [← c_ne_iff w _ hwpos, hc, c_ne_iff v _ hvpos]
      · rw [← c_ne_iff v _ hvpos, ← hc, c_ne_iff w _ hwpos]
    have hPeq : P w = P v := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply Set.Infinite.mono (s := Set.range (fun k : ℕ => (k : ℚ)))
      · rintro x ⟨k, rfl⟩
        simp only [Set.mem_ofPred_eq]
        have s1 := c_step w hwpos k
        have s2 := c_step v hvpos k
        rw [← ha, ← hc, ← hc] at s2
        have hne : c w ((k + 1) * ∑ i, w i) ≠ 0 := (c_pos w hwpos (k + 1)).ne'
        have : (((P w).eval (k : ℚ) : ℚ) : ℝ) = (((P v).eval (k : ℚ) : ℚ) : ℝ) := by
          apply mul_left_cancel₀ hne
          rw [s1, s2]
        exact_mod_cast this
      · exact Set.infinite_range_of_injective Nat.cast_injective
    rw [← P_count w hw, ← P_count v hv, hPeq]
