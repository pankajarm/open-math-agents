import OMAStatements.S_oeis_a255819_c2
import Mathlib

/-! Part (i): the proof now on upstream main, with the namespaces renamed. Parts (ii) and (iii)
are new here. -/


open PowerSeries Finset OMA.S_oeis_a255819_c2 in
theorem A255819C2Aux.partI :
    (∀ n : ℕ, OMA.S_oeis_a255819_c2.a (n + 5) % 10 = OMA.S_oeis_a255819_c2.a n % 10) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ n : ℕ, OMA.S_oeis_a255819_c2.a (n + k) ≡ OMA.S_oeis_a255819_c2.a n [MOD k]) := by
  let d : ℕ → ℕ := fun i => i^3
  have h1 : d 1 = 1 := by decide +kernel
  let f : ℕ⟦X⟧ := X * PowerSeries.mk fun j => d (j+1)
  let t (n r : ℕ) := n.descFactorial (n-r) * coeff n (f^r)
  have recA (n) : a (n+1) = ∑ j ∈ range (n+1),
      n.descFactorial j * (j+1) * d (j+1) * a (n-j) := by
    rw [a]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ]
    unfold d
    ring
  have cut (n r : ℕ) (h : n < r) : coeff n (f^r) = 0 := by
    simp [f,mul_pow,coeff_X_pow_mul',h.not_ge]
  have scale (n r) : r.factorial*t n r = n.factorial * coeff n (f^r) := by
    by_cases h : r ≤ n
    · have e := Nat.factorial_mul_descFactorial (show n-r ≤ n by omega)
      rw [Nat.sub_sub_self h] at e
      simp only [t,← mul_assoc,e]
    simp [t,cut _ _ (by omega : n < r)]
  have step (n r) : t (n+1) (r+1) =
      ∑ j ∈ range (n+1), n.descFactorial j * (j+1) * d (j+1) * t (n-j) r := by
    have h := congrArg (coeff n) (derivative_pow f (r+1))
    rw [coeff_derivative,Nat.cast_id,Nat.add_sub_cancel,mul_assoc,
      ← map_natCast (C (R := ℕ)),coeff_C_mul,mul_comm (f^r),coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    have cf (i) : coeff (i+1) f = d (i+1) := by simp [f]
    simp only [coeff_derivative,cf,Nat.cast_id] at h
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (r+1))
    rw [scale,Nat.factorial_succ,mul_comm (n+1),mul_assoc,mul_comm (n+1),
      h,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.factorial_succ,← Nat.factorial_mul_descFactorial (show j ≤ n by simpa using hj)]
    linear_combination (r+1)*n.descFactorial j*(j+1)*d (j+1)*(scale (n-j) r).symm
  have expn (n) : a n = ∑ r ∈ range (n+1), t n r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [a,t]
      | succ n =>
        rw [recA,sum_range_succ' (t (n+1)),show t (n+1) 0 = 0 by simp [t,coeff_one],add_zero]
        simp_rw [step]
        rw [sum_comm]
        refine sum_congr rfl fun j hj => ?_
        rw [ih (n-j) (by omega),← mul_sum]
        congr 1
        apply sum_subset (range_mono (by omega))
        intro r _ h
        simp only [mem_range] at h
        simp [t,cut _ _ (by omega : n-j < r)]
  have shift (k n : ℕ) : a (n+k) ≡ a n [MOD k] := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have diag : t k k = 1 := by simp [t,f,mul_pow,coeff_X_pow_mul',coeff_zero_eq_constantCoeff,h1]
        rw [zero_add,expn,sum_range_succ,diag,a]
        suffices k ∣ ∑ r ∈ range k, t k r by
          simpa using (Nat.modEq_zero_iff_dvd.mpr this).add_right 1
        refine dvd_sum fun r hr => ?_
        simp only [mem_range] at hr
        cases k with
        | zero => omega
        | succ k =>
          simp only [t,show k+1-r=k-r+1 by omega,Nat.succ_descFactorial_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      | succ n =>
        rw [Nat.succ_add,recA,recA,← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [sum_subset (range_mono (by omega : n+1 ≤ n+k+1)) fun j _ h => by
          simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by simpa using h : n < j)]]
        refine sum_congr rfl fun j _ => ?_
        rw [← descPochhammer_eval_eq_descFactorial,← descPochhammer_eval_eq_descFactorial,
          Nat.cast_add,ZMod.natCast_self,add_zero,descPochhammer_eval_eq_descFactorial]
        rcases lt_or_ge n j with h|h
        · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
        rw [show n+k-j=n-j+k by omega,(ZMod.natCast_eq_natCast_iff ..).mpr (ih (n-j) (by omega))]
  have odd (n : ℕ) : a n ≡ 1 [MOD 2] := by
    induction n using Nat.twoStepInduction with
    | zero => decide +kernel
    | one => decide +kernel
    | more n h _ => exact (shift 2 n).trans h
  have period (n) : a (n+5) % 10 = a n % 10 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 5)).mp
      ⟨(odd (n+5)).trans (odd n).symm,shift 5 n⟩
  exact ⟨period,fun k _ => shift k⟩

namespace A255819C2Aux
open OMA.S_oeis_a255819_c2 PowerSeries Finset

lemma cc_cubes : constantCoeff cubes = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cubes]

lemma hasSubst_cubes : HasSubst cubes := HasSubst.of_constantCoeff_zero' cc_cubes

lemma cc_egf : constantCoeff egf = 1 := by
  have h1 : egf = (exp ℚ - 1).subst cubes + 1 := by
    rw [egf, subst_sub hasSubst_cubes, ← coe_substAlgHom hasSubst_cubes, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((exp ℚ - 1).subst cubes) = 0 :=
    constantCoeff_subst_eq_zero cc_cubes _ (by simp [constantCoeff_exp])
  rw [h1, map_add]
  erw [h2]
  simp

lemma deriv_egf : d⁄dX ℚ egf = d⁄dX ℚ cubes * egf := by
  rw [egf, derivative_subst hasSubst_cubes, derivative_exp, mul_comm]

lemma coeff_rec (n : ℕ) : coeff (n + 1) egf * ((n : ℚ) + 1) =
    ∑ k ∈ range (n + 1), ((k : ℚ) + 1) ^ 4 * coeff (n - k) egf := by
  have h := congrArg (coeff n) deriv_egf
  rw [coeff_derivative, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (d⁄dX ℚ cubes) * coeff j egf)] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  simp only [coeff_derivative, cubes, coeff_mk]
  push_cast
  ring

lemma expansion_zero : expansion 0 = 1 := by
  simp [expansion, coeff_zero_eq_constantCoeff_apply, cc_egf]

lemma expansion_succ (n : ℕ) : expansion (n + 1) =
    ∑ k ∈ range (n + 1), (Nat.choose n k : ℚ) * ((k + 1).factorial : ℚ) * ((k : ℚ) + 1) ^ 3 *
      expansion (n - k) := by
  have h := coeff_rec n
  unfold expansion
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show ((n : ℚ) + 1) * (n.factorial : ℚ) * coeff (n + 1) egf =
      (n.factorial : ℚ) * (coeff (n + 1) egf * ((n : ℚ) + 1)) by ring, h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by simp at hk; omega
  have hc : ((Nat.choose n k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ)) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← hc]
  ring

lemma expansion_eq (n : ℕ) : expansion n = (a n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [expansion_zero, a]; simp
    | succ n =>
      rw [expansion_succ, a]
      push_cast
      refine sum_congr rfl fun k hk => ?_
      rw [ih (n - k) (by omega)]

end A255819C2Aux

open A255819C2Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a255819_c2.main := by
  obtain ⟨hp, hk⟩ := partI
  refine ⟨⟨hp, hk⟩, expansion_eq, ?_, ?_⟩
  · intro n
    have h : OMA.S_oeis_a255819_c2.a n ≡ OMA.S_oeis_a255819_c2.a (n + 5) [MOD 10] := (hp n).symm
    obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.1 h)
    refine ⟨z, ?_⟩
    rw [expansion_eq, expansion_eq]
    exact_mod_cast hz
  · intro k h2 n
    obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.1 (hk k h2 n).symm)
    refine ⟨z, ?_⟩
    rw [expansion_eq, expansion_eq]
    exact_mod_cast hz
