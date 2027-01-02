import OMAStatements.S_oeis_a226839_c2
import Mathlib

namespace A226839C2

open OMA.S_oeis_a226839_c2 PowerSeries

theorem three_dvd_div (m : ℕ) (hm : 2 ≤ m) : 3 ∣ (tri m).factorial / m.factorial := by
  have hle : m ≤ tri m := by
    unfold tri
    have : 2 * m ≤ m * (m + 1) := by nlinarith
    omega
  have hd : (tri m).factorial / m.factorial = (tri m).descFactorial (tri m - m) := by
    rw [Nat.descFactorial_eq_div (Nat.sub_le _ _), Nat.sub_sub_self hle]
  rw [hd]
  rcases Nat.lt_or_ge m 3 with h | h
  · have h2 : m = 2 := by omega
    subst h2
    decide
  · have h3 : 3 ≤ tri m - m := by
      unfold tri
      have : 2 * m + 6 ≤ m * (m + 1) := by nlinarith
      omega
    exact (Nat.dvd_factorial (by norm_num) h3).trans (Nat.factorial_dvd_descFactorial _ _)

theorem step (n : ℕ) : a (n + 1) ≡ a n [MOD 3] := by
  rw [a, Fin.sum_univ_succ]
  have h0 : (if tri ((0 : Fin (n + 1)).1 + 1) ≤ n + 1 then
      ((tri ((0 : Fin (n + 1)).1 + 1)).factorial / ((0 : Fin (n + 1)).1 + 1).factorial) *
        Nat.choose n (tri ((0 : Fin (n + 1)).1 + 1) - 1) * a (n + 1 - tri ((0 : Fin (n + 1)).1 + 1))
      else 0) = a n := by
    simp [tri]
  rw [h0]
  have hrest : 3 ∣ ∑ i : Fin n, (if tri ((Fin.succ i).1 + 1) ≤ n + 1 then
      ((tri ((Fin.succ i).1 + 1)).factorial / ((Fin.succ i).1 + 1).factorial) *
        Nat.choose n (tri ((Fin.succ i).1 + 1) - 1) * a (n + 1 - tri ((Fin.succ i).1 + 1))
      else 0) := by
    apply Finset.dvd_sum
    intro i _
    split_ifs
    · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (three_dvd_div _ (by simp)) _) _
    · exact dvd_zero 3
  obtain ⟨c, hc⟩ := hrest
  rw [hc]
  unfold Nat.ModEq
  omega

theorem parent : ∀ n : ℕ, a n ≡ 1 [MOD 3] := by
  intro n
  induction n with
  | zero => rw [a.eq_1]
  | succ n ih => exact (step n).trans ih

/-! The e.g.f. side. -/

theorem le_tri (m : ℕ) : m ≤ tri m := by
  unfold tri
  have : 2 * m ≤ m * (m + 1) := by rcases m with _ | m <;> [simp; nlinarith]
  omega

theorem one_le_tri (k : ℕ) : 1 ≤ tri (k + 1) := (by omega : 1 ≤ k + 1).trans (le_tri _)

theorem cc_inner : constantCoeff innerSeries = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, innerSeries, coeff_mk]
  simp

theorem hasSubst_inner : HasSubst innerSeries := HasSubst.of_constantCoeff_zero' cc_inner

theorem cc_egf : constantCoeff egf = 1 := by
  have h1 : egf = (exp ℚ - 1).subst innerSeries + 1 := by
    rw [egf, subst_sub hasSubst_inner, ← coe_substAlgHom hasSubst_inner, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((exp ℚ - 1).subst innerSeries) = 0 :=
    constantCoeff_subst_eq_zero cc_inner _ (by simp [constantCoeff_exp])
  rw [h1, map_add]
  erw [h2]
  simp

theorem d_egf : d⁄dX ℚ egf = d⁄dX ℚ innerSeries * egf := by
  rw [egf, derivative_subst hasSubst_inner, derivative_exp, mul_comm]

/-- The coefficient of the inner series as a sum over any long enough range. -/
theorem coeff_inner (d N : ℕ) (h : d ≤ N) :
    coeff d innerSeries =
      ∑ k ∈ Finset.range N, if tri (k + 1) = d then (1 : ℚ) / ((k + 1).factorial : ℚ) else 0 := by
  rw [innerSeries, coeff_mk]
  have himg : Finset.Icc 1 d = (Finset.range d).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hm; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [himg, Finset.sum_image (by intro x _ y _ hxy; simpa using hxy)]
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    have := le_tri (k + 1)
    rw [if_neg (by omega)]

theorem inner_sum (n t : ℕ) (ht : 1 ≤ t) (g : ℕ → ℚ) :
    (∑ j ∈ Finset.range (n + 1), if t = j + 1 then g j else 0) =
      if t ≤ n + 1 then g (t - 1) else 0 := by
  have hiff : ∀ j, (t = j + 1) ↔ (j = t - 1) := fun j => by omega
  simp_rw [hiff]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | omega

theorem rec_egf (n : ℕ) :
    ((n : ℚ) + 1) * coeff (n + 1) egf =
      ∑ k ∈ Finset.range (n + 1), if tri (k + 1) ≤ n + 1 then
        (tri (k + 1) : ℚ) / ((k + 1).factorial : ℚ) * coeff (n + 1 - tri (k + 1)) egf else 0 := by
  have h := congrArg (coeff n) d_egf
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm, h]
  simp_rw [coeff_derivative]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      coeff (j + 1) innerSeries * ((j : ℚ) + 1) * coeff (n - j) egf =
        ∑ k ∈ Finset.range (n + 1), if tri (k + 1) = j + 1 then
          (1 : ℚ) / ((k + 1).factorial : ℚ) * ((j : ℚ) + 1) * coeff (n - j) egf else 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [coeff_inner (j + 1) (n + 1) (by omega), Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_sum n (tri (k + 1)) (one_le_tri k)
    (fun j => (1 : ℚ) / ((k + 1).factorial : ℚ) * ((j : ℚ) + 1) * coeff (n - j) egf)]
  split_ifs with hk
  · have h1 := one_le_tri k
    have e1 : (((tri (k + 1) - 1 : ℕ) : ℚ) + 1) = (tri (k + 1) : ℚ) := by
      rw [Nat.cast_sub h1]; ring
    have e2 : n - (tri (k + 1) - 1) = n + 1 - tri (k + 1) := by omega
    rw [e1, e2]; ring
  · rfl

theorem egfTerm_eq : ∀ n : ℕ, egfTerm n = (a n : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [egfTerm, coeff_zero_eq_constantCoeff_apply, cc_egf, a.eq_1]; simp
    · have hr := rec_egf n
      have hE : egfTerm (n + 1) = (n.factorial : ℚ) * (((n : ℚ) + 1) * coeff (n + 1) egf) := by
        rw [egfTerm, Nat.factorial_succ]; push_cast; ring
      rw [hE, hr, a, Nat.cast_sum, Fin.sum_univ_eq_sum_range
        (fun k => ((if tri (k + 1) ≤ n + 1 then
          ((tri (k + 1)).factorial / (k + 1).factorial) *
            Nat.choose n (tri (k + 1) - 1) * a (n + 1 - tri (k + 1)) else 0 : ℕ) : ℚ)) (n + 1),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs with hk
      · set T := tri (k + 1) with hT
        have h1 : 1 ≤ T := one_le_tri k
        have hkT : k + 1 ≤ T := le_tri (k + 1)
        have hlt : n + 1 - T < n + 1 := by omega
        have hih := ih (n + 1 - T) hlt
        rw [egfTerm] at hih
        have hdiv : (((T.factorial / (k + 1).factorial : ℕ)) : ℚ) =
            (T.factorial : ℚ) / ((k + 1).factorial : ℚ) :=
          Nat.cast_div (Nat.factorial_dvd_factorial hkT) (by positivity)
        have hch := Nat.choose_mul_factorial_mul_factorial (n := n) (k := T - 1) (by omega)
        have e2 : n - (T - 1) = n + 1 - T := by omega
        rw [e2] at hch
        have hch' : ((n.choose (T - 1) : ℕ) : ℚ) * ((T - 1).factorial : ℚ) *
            ((n + 1 - T).factorial : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hch
        have hTf : (T : ℚ) * ((T - 1).factorial : ℚ) = (T.factorial : ℚ) := by
          exact_mod_cast Nat.mul_factorial_pred (by omega : T ≠ 0)
        push_cast
        rw [hdiv, ← hih, ← hTf, ← hch']
        have : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
        field_simp
      · simp

end A226839C2

theorem OMA.solution : type_of% @OMA.S_oeis_a226839_c2.main := by
  refine ⟨A226839C2.parent, A226839C2.egfTerm_eq, fun n => ⟨OMA.S_oeis_a226839_c2.a n,
    A226839C2.egfTerm_eq n, A226839C2.parent n⟩⟩
