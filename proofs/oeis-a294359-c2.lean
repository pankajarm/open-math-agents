import OMAStatements.S_oeis_a294359_c2
import Mathlib

-- Proof of the A294359 edition.
-- (i) is the merged parent proof (credited on the site to @Volkopat, PR #34143 of
-- lefttosolve2/open-math-agents, the latest credit record; its header also credits @matteson,
-- @semyonfox and @StarrySky123123), copied with its lemmas and tactic body unchanged inside the
-- namespace `A294359c2Proof` (its `open` line now names the edition's namespace); its final
-- theorem is `parent_main`.
-- (ii) and (iii) are this edition's own, in `A294359c2Claim`.

namespace A294359c2Proof
-- Credit: @Volkopat
-- Credit: @matteson
-- Credit: @semyonfox
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A294359
open OMA.S_oeis_a294359_c2 PowerSeries

abbrev R := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))
lemma squareSeries (f : R) : f^2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=f) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

-- In characteristic two, the diagonal of g^(2n) vanishes for n>0.
lemma diag (g : R) (n : ℕ) (hn : 0 < n) : coeff n (g^(2*n)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pow_mul',squareSeries,coeff_expand]
    split
    · have p := ih (n/2) (by omega) (by omega)
      rwa [show 2*(n/2)=n by omega] at p
    rfl

-- For even n, multiplying a square by b = 1+X f² leaves its nth
-- coefficient unchanged. For odd n the entire power is a square.
lemma vanish (b f : R) (h : b = 1+X*f^2) (n t : ℕ) (hn : 0<n) :
    coeff n (b^(n*(n+2*t)+1)) = 0 := by
  rcases Nat.even_or_odd n with ⟨r,rfl⟩|⟨r,rfl⟩
  · rw [show (r+r)*(r+r+2*t)+1 = 1+(r+t)*(2*(r+r)) by ring,pow_add,pow_one,pow_mul]
    have s (g : R) (k : ℕ) (p : 0<k) (q : 2 ∣ k) : coeff k (b*g^(2*k)) = 0 := by
      rw [h,add_mul,one_mul,map_add,diag g k p,zero_add,mul_assoc,pow_mul',← mul_pow,squareSeries]
      cases k
      · omega
      rw [coeff_succ_X_mul,coeff_expand,if_neg (by omega)]
    exact s _ _ hn (by omega)
  rw [show (2*r+1)*(2*r+1+2*t)+1 = (2*r*(r+t)+2*r+t+1)*2 by ring,
    pow_mul,squareSeries,coeff_expand,if_neg (by omega)]

theorem parent_main :
    ∀ (F : PowerSeries ℤ),
      PowerSeries.constantCoeff F = 1 →
      F = PowerSeries.subst (PowerSeries.X ^ 2) F +
          PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 4) F →
      ∀ n : ℕ, 1 ≤ n → Even (PowerSeries.coeff n ((Ring.inverse F) ^ ((n + 1) ^ 2))) := by
  intro F z e n hn
  let B := Ring.inverse F
  let f := red F
  let b := red B
  have u : f*b = 1 := by
    unfold f b B; rw [← map_mul,Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr
      (by rw [z]; exact isUnit_one)),map_one]
  have eq : f = f^2+X*(f^2)^2 := by
    rw [← expand_apply 2 (by decide),← expand_apply (2*2) (by decide),
      expand_mul 2 (by decide) 2 (by decide)] at e
    simpa only [f,red,map_add,map_mul,map_X,map_expand,← squareSeries] using congrArg red e
  have hb : b = 1+X*f^2 := by
    linear_combination b^2*eq + ((f*b+1)*(1+X*f^2)-b)*u
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change coeff n (red (B^((n+1)^2))) = 0
  rw [map_pow,show (n+1)^2 = n*(n+2*1)+1 by ring]
  exact vanish b f hb _ 1 hn

end A294359c2Proof

namespace A294359c2Claim

open OMA.S_oeis_a294359_c2 PowerSeries

theorem fib_iff (n : ℕ) :
    Fibbinary n ↔ ¬ (n % 2 = 1 ∧ n / 2 % 2 = 1) ∧ Fibbinary (n / 2) := by
  unfold Fibbinary
  constructor
  · intro h
    refine ⟨fun hc => h 0 ?_, fun i hi => h (i + 1) ?_⟩
    · rw [Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero]; simp [hc.1, hc.2]
    · rw [Nat.testBit_succ, Nat.testBit_succ]; exact hi
  · rintro ⟨h0, h⟩ i hi
    rcases i with _ | i
    · apply h0
      rw [Nat.testBit_succ, Nat.testBit_zero, Nat.testBit_zero] at hi
      simpa using hi
    · rw [Nat.testBit_succ, Nat.testBit_succ] at hi
      exact h i hi

theorem fib_even (m : ℕ) : Fibbinary (2 * m) ↔ Fibbinary m := by
  rw [fib_iff]; simp [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]

theorem fib_one (m : ℕ) : Fibbinary (4 * m + 1) ↔ Fibbinary m := by
  rw [fib_iff, show (4 * m + 1) / 2 = 2 * m by omega, fib_even]
  simp [show (2 * m) % 2 = 0 by omega]

theorem fib_three (m : ℕ) : ¬ Fibbinary (4 * m + 3) := by
  rw [fib_iff]
  simp [show (4 * m + 3) % 2 = 1 by omega, show (4 * m + 3) / 2 % 2 = 1 by omega]

theorem fib_zero : Fibbinary 0 := fun i => by simp

/-- The coefficients of the right side of the equation. -/
theorem rhs_coeff (G : PowerSeries ℤ) (n : ℕ) :
    coeff n (subst (X ^ 2) G + X * subst (X ^ 4) G) =
      (if 2 ∣ n then coeff (n / 2) G else 0) +
        (if n = 0 then 0 else if 4 ∣ n - 1 then coeff ((n - 1) / 4) G else 0) := by
  rw [← expand_apply 2 (by norm_num), ← expand_apply 4 (by norm_num), map_add, coeff_expand]
  congr 1
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_expand]
    simp

theorem coeff_fib (n : ℕ) : coeff n fibSeries = by classical exact if Fibbinary n then 1 else 0 := by
  simp [fibSeries]

theorem exists_sol : constantCoeff fibSeries = 1 ∧
    fibSeries = subst (X ^ 2) fibSeries + X * subst (X ^ 4) fibSeries := by
  classical
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_fib, if_pos fib_zero]
  · ext n
    rw [rhs_coeff, coeff_fib]
    obtain ⟨k, hk | hk | hk | hk⟩ : ∃ k, n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨
        n = 4 * k + 3 := ⟨n / 4, by omega⟩
    · subst hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [coeff_fib, fib_zero]
      · have e : 4 * k = 2 * (2 * k) := by ring
        rw [if_pos (show 2 ∣ 4 * k by omega), if_neg (show 4 * k ≠ 0 by omega),
          if_neg (show ¬ 4 ∣ 4 * k - 1 by omega), add_zero,
          show 4 * k / 2 = 2 * k by omega, coeff_fib, e]
        simp [fib_even]
    · subst hk
      rw [if_neg (show ¬ 2 ∣ 4 * k + 1 by omega), if_neg (show 4 * k + 1 ≠ 0 by omega),
        if_pos (show 4 ∣ 4 * k + 1 - 1 by omega), zero_add,
        show (4 * k + 1 - 1) / 4 = k by omega, coeff_fib]
      simp [fib_one]
    · subst hk
      have e : 4 * k + 2 = 2 * (2 * k + 1) := by ring
      rw [if_pos (show 2 ∣ 4 * k + 2 by omega), if_neg (show 4 * k + 2 ≠ 0 by omega),
        if_neg (show ¬ 4 ∣ 4 * k + 2 - 1 by omega), add_zero,
        show (4 * k + 2) / 2 = 2 * k + 1 by omega, coeff_fib, e]
      simp [fib_even]
    · subst hk
      rw [if_neg (show ¬ 2 ∣ 4 * k + 3 by omega), if_neg (show 4 * k + 3 ≠ 0 by omega),
        if_neg (show ¬ 4 ∣ 4 * k + 3 - 1 by omega), add_zero]
      simp [fib_three]

theorem unique (F : PowerSeries ℤ) (h0 : constantCoeff F = 1)
    (h : F = subst (X ^ 2) F + X * subst (X ^ 4) F) : F = fibSeries := by
  have hf := exists_sol
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, hf.1]
    have eF := congrArg (coeff n) h
    have eG := congrArg (coeff n) hf.2
    rw [rhs_coeff] at eF eG
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, if_false] at eF eG
    rw [eF, eG]
    congr 1
    · split_ifs with h2
      · exact ih (n / 2) (by omega)
      · rfl
    · split_ifs with h4
      · exact ih ((n - 1) / 4) (by omega)
      · rfl

end A294359c2Claim

theorem OMA.solution : type_of% @OMA.S_oeis_a294359_c2.main :=
  ⟨A294359c2Proof.parent_main, A294359c2Claim.exists_sol, A294359c2Claim.unique⟩
