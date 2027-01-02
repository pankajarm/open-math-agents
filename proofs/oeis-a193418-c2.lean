import OMAStatements.S_oeis_a193418_c2

/-! Everything from here to the line "New part" is copied from the merged parent disproof
`proofs/oeis-a193418.lean` (upstream main), only renamed to the `-c2` statement; its final
theorem, renamed `parent_main`, proves conjunct 1. The parent proof file names no handle; the PR
that filed the file now on main was not found. -/

namespace OMA.S_oeis_a193418_c2.Proof

open scoped NNReal
open Polynomial Filter

private noncomputable def val (p : Polynomial ℝ≥0) (x : ℝ≥0) : ℝ := ((p.eval x : ℝ≥0) : ℝ)

private theorem val_nonneg (p : Polynomial ℝ≥0) (x : ℝ≥0) : 0 ≤ val p x := (p.eval x).property

private theorem tree_rule (h : Nat) (x : ℝ≥0) :
    val (planted (h+1)) x=1+(x:ℝ)/3*(val (planted h) x^3+2*val (planted h) (x^3)) := by
  simp [val,planted,eval_comp]
  ring_nf; simp

private theorem spine_rule (h : Nat) (x : ℝ≥0) :
    val (spine (h+1)) x=1+(x:ℝ)*val (planted h) x^2*val (spine h) x := by
  simp [val,spine]

private theorem small (h : Nat) (x : ℝ≥0) (hx : (x:ℝ) ≤ 1/50) :
    val (planted h) x ≤ 21/20 := by
  induction h generalizing x with
  | zero => norm_num [val,planted]
  | succ h ih =>
    have p : (x:ℝ) ≤ 1 := by linarith
    have cub : (x:ℝ)^3 ≤ (x:ℝ) := by
      have t : (x:ℝ)^3 ≤ (x:ℝ)^1 := pow_le_pow_of_le_one x.property p (by decide : 1 ≤ 3)
      rwa [pow_one] at t
    have x3 : ((x^3:ℝ≥0):ℝ) ≤ 1/50 := by simpa using cub.trans hx
    rw [tree_rule]
    calc
      _ ≤ 1+(1/50:ℝ)/3*((21/20:ℝ)^3+2*(21/20:ℝ)) := by
        have a := ih x hx
        have b := ih (x^3) x3
        have c := pow_le_pow_left₀ (val_nonneg (planted h) x) a 3
        have d : 0 ≤ val (planted h) x^3+2*val (planted h) (x^3) :=
          add_nonneg (pow_nonneg (val_nonneg _ _) _) (mul_nonneg (by norm_num) (val_nonneg _ _))
        have est := mul_le_mul (show (x:ℝ)/3 ≤ (1/50:ℝ)/3 by linarith)
          (show val (planted h) x^3+2*val (planted h) (x^3) ≤ (21/20:ℝ)^3+2*(21/20:ℝ) by linarith)
          d (by norm_num)
        linarith only [est]
      _ ≤ _ := by norm_num

private noncomputable def r : ℝ≥0 := 4/15
private theorem r_value : (r:ℝ)=4/15 := by norm_num [r]
private theorem tree_bound (h : Nat) : val (planted h) r ≤ 3/2 := by
  induction h with
  | zero => norm_num [val,planted]
  | succ h ih =>
    rw [tree_rule,r_value]
    have sm := small h (r^3) (by norm_num [r])
    calc
      _ ≤ 1+(4/15:ℝ)/3*((3/2:ℝ)^3+2*(21/20:ℝ)) := by
        gcongr; exact val_nonneg _ _
      _ ≤ _ := by norm_num

private theorem spine_bound (h : Nat) : val (spine h) r ≤ 5/2 := by
  induction h with
  | zero => norm_num [val,spine]
  | succ h ih =>
    rw [spine_rule,r_value]
    calc
      _ ≤ 1+(4/15:ℝ)*(3/2:ℝ)^2*(5/2:ℝ) := by
        have tree := tree_bound h
        gcongr <;> exact val_nonneg _ _
      _ ≤ _ := by norm_num

private theorem single_coeff (p : Polynomial ℝ≥0) (n : Nat) :
    p.coeff n*r^n ≤ p.eval r := by
  let d := max (p.natDegree+1) (n+1)
  rw [eval_eq_sum_range' (n:=d) (by dsimp [d]; omega)]
  have hn : n ∈ Finset.range d := Finset.mem_range.mpr (by dsimp [d]; omega)
  exact Finset.single_le_sum (f:=fun i => p.coeff i*r^i) (fun i _ => bot_le) hn

theorem chemical_bound (n : Nat) : chemical n ≤ (5/2:ℝ)*(15/4:ℝ)^n := by
  have hc := single_coeff (spine n) n
  have ce : chemical n*(4/15:ℝ)^n ≤ val (spine n) r := by
    unfold chemical val
    rw [← r_value]
    exact_mod_cast hc
  have e := mul_le_mul_of_nonneg_right (ce.trans (spine_bound n)) (show (0:ℝ) ≤ (15/4:ℝ)^n by positivity)
  rwa [mul_assoc,← mul_pow,show (4/15:ℝ)*(15/4)=1 by norm_num,one_pow,mul_one] at e

private theorem ordinary_bound (n : Nat) : comparison n ≤ 9*3^n := by
  have sum_bound (m : Nat) : (∑ i ∈ Finset.range m, 3^i) ≤ 3^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ]
      omega
  calc comparison n ≤ ∑ i ∈ Finset.range (n+2), 3^i := by
         apply Finset.sum_le_sum
         intro i _
         exact (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
       _ ≤ _ := by simpa [pow_add,mul_comm] using sum_bound (n+2)

private theorem diff_bound (n : Nat) :
    |chemical n-comparison n| ≤ 12*(15/4:ℝ)^n := by
  have a := chemical_bound n
  have b : (comparison n:ℝ) ≤ 9*(3:ℝ)^n := by exact_mod_cast ordinary_bound n
  have c : (3:ℝ)^n ≤ (15/4:ℝ)^n := by gcongr; norm_num
  have p := val_nonneg (spine n) r
  have nn : 0 ≤ chemical n := ((spine n).coeff n).property
  have nc : (0:ℝ) ≤ comparison n := by positivity
  rw [abs_le]
  constructor <;> nlinarith only [a,b,c,nn,nc,pow_nonneg (by norm_num : (0:ℝ) ≤ 15/4) n]

private theorem log_bound (n : Nat) :
    Real.log (chemical n-comparison n) ≤ Real.log 12+(n:ℝ)*Real.log (15/4) := by
  by_cases zero : chemical n-comparison n=0
  · rw [zero,Real.log_zero]
    positivity
  have l := Real.log_le_log (abs_pos.mpr zero) (diff_bound n)
  rwa [Real.log_abs,Real.log_mul (by norm_num) (by positivity),Real.log_pow] at l

theorem wrong_exponential_rate :
    ¬ Tendsto (fun n : Nat => Real.log (chemical n-comparison n)/
      (Real.log 2*(2*(n:ℝ)-11))) atTop (nhds 1) := by
  intro claim
  have small (v : ℝ) : Tendsto (fun n : Nat => v/(n:ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat v
  have scale : Tendsto (fun n : Nat => Real.log 2*(2-11/(n:ℝ))) atTop (nhds (Real.log 2*2)) := by
    simpa using (tendsto_const_nhds (x:=Real.log 2)).mul
      ((tendsto_const_nhds (x:=(2:ℝ))).sub (small 11))
  have actual : Tendsto (fun n : Nat => Real.log (chemical n-comparison n)/(n:ℝ))
      atTop (nhds (Real.log 2*2)) := by
    apply (show Tendsto _ _ (nhds (Real.log 2*2)) by simpa using claim.mul scale).congr'
    filter_upwards [eventually_ge_atTop 6] with n hn
    have nn : (6:ℝ) ≤ n := by exact_mod_cast hn
    have d : 2*(n:ℝ)-11≠0 := by linarith
    have l : Real.log 2≠0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  have up : Tendsto (fun n : Nat => Real.log 12/(n:ℝ)+Real.log (15/4)) atTop
      (nhds (Real.log (15/4))) := by simpa using (small (Real.log 12)).add_const (Real.log (15/4))
  have contra := le_of_tendsto_of_tendsto' actual up (fun n => by
    by_cases z : n=0
    · subst n
      simp
      positivity
    · have pos : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero z
      rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne']
      simpa [mul_comm] using log_bound n)
  have lt : Real.log (15/4)<Real.log (2^2) :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_pow] at lt
  norm_num at lt
  linarith

end OMA.S_oeis_a193418_c2.Proof

open OMA.S_oeis_a193418_c2.Proof in
theorem parent_main : ¬ Filter.Tendsto (fun n : Nat =>
    Real.log (OMA.S_oeis_a193418_c2.chemical n - OMA.S_oeis_a193418_c2.comparison n) /
    (Real.log 2*(2*(n:ℝ)-11))) Filter.atTop (nhds 1) :=
  wrong_exponential_rate

/-! New part: conjuncts 2 and 3. `3^m mod 16` runs through `1, 3, 9, 11`, so
`16 (⌊3^m/8⌋ - ⌊3^m/16⌋) = 3^m - r_m + 16 e_m` with `e_m = 1` for `m ≡ 2, 3 (mod 4)`; induction gives
`32 a(n) = 9·3^n + 4n + 1 - f(n)` with `f = 10, 0, -6, 0` by `n mod 4`, and `f(n) =
(1 + (-1)^n)(1 + 4 i^n)`. The denominator is `-(1-3x)(1-x)(1-x^4)`, which kills `3^n`, `4n+1` and the
period-4 term, so the coefficients of degree `≥ 7` of the product vanish; degrees `0..6` are
computed. This part does not use the parent's lemmas. -/
namespace OMA.A193418C2New
open OMA.S_oeis_a193418_c2 PowerSeries

/-- The periodic correction `(1 + (-1)^n)(1 + 4 i^n)`: `10`, `0`, `-6`, `0` for `n ≡ 0, 1, 2, 3 (mod 4)`. -/
def f (n : ℕ) : ℤ := if n % 4 = 0 then 10 else if n % 4 = 2 then -6 else 0

lemma pow_mod (m : ℕ) : 3 ^ m % 16 = if m % 4 = 0 then 1 else if m % 4 = 1 then 3
    else if m % 4 = 2 then 9 else 11 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
      simp [h, show (m + 1) % 4 = (m % 4 + 1) % 4 by omega]

lemma closed (n : ℕ) : 32 * (comparison n : ℤ) = 9 * 3 ^ n + 4 * n + 1 - f n := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold comparison at ih ⊢
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih]
    have hm := pow_mod (n + 1 + 1)
    have hp : (3 : ℕ) ^ (n + 1 + 1) = 9 * 3 ^ n := by ring
    have hz : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    have hc : ((3 ^ (n + 1 + 1) / 8 - 3 ^ (n + 1 + 1) / 16 : ℕ) : ℤ) =
        ((3 ^ (n + 1 + 1) / 8 : ℕ) : ℤ) - ((3 ^ (n + 1 + 1) / 16 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.div_le_div_left (by norm_num) (by norm_num))]
    rw [hc, hz]
    have hz' : ((3 ^ n : ℕ) : ℤ) = (3 : ℤ) ^ n := by push_cast; rfl
    rw [← hz']
    unfold f
    generalize 3 ^ n = y at hm hp
    rw [hp] at hm ⊢
    push_cast
    split_ifs at hm ⊢ <;> omega

lemma shift (n : ℕ) : f (n + 4) = f n := by
  unfold f; rw [show (n + 4) % 4 = n % 4 by omega]

/-- The name of the entry: `∑ a(n) x^n = x (x^2 + x - 1) / (3x^6 - 4x^5 + x^4 - 3x^2 + 4x - 1)`. -/
theorem gf : PowerSeries.mk (fun n => (comparison n : ℚ)) *
    (3 * X ^ 6 - 4 * X ^ 5 + X ^ 4 - 3 * X ^ 2 + 4 * X - 1) = X * (X ^ 2 + X - 1) := by
  have hq : ∀ n, (comparison n : ℚ) = ((9 * 3 ^ n + 4 * n + 1 - f n : ℤ) : ℚ) / 32 := by
    intro n; rw [← closed]; push_cast; ring
  have e : PowerSeries.mk (fun n => (comparison n : ℚ)) *
      (3 * X ^ 6 - 4 * X ^ 5 + X ^ 4 - 3 * X ^ 2 + 4 * X - 1) =
      C (3 : ℚ) * (PowerSeries.mk (fun n => (comparison n : ℚ)) * X ^ 6) -
      C (4 : ℚ) * (PowerSeries.mk (fun n => (comparison n : ℚ)) * X ^ 5) +
      PowerSeries.mk (fun n => (comparison n : ℚ)) * X ^ 4 -
      C (3 : ℚ) * (PowerSeries.mk (fun n => (comparison n : ℚ)) * X ^ 2) +
      C (4 : ℚ) * (PowerSeries.mk (fun n => (comparison n : ℚ)) * X ^ 1) -
      PowerSeries.mk (fun n => (comparison n : ℚ)) := by
    simp only [map_ofNat]; ring
  rw [e, show (X : ℚ⟦X⟧) * (X ^ 2 + X - 1) = X ^ 3 + X ^ 2 - X ^ 1 by ring]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases (show n < 7 ∨ 7 ≤ n by omega) with hn | hn
  · interval_cases n <;> norm_num [comparison, Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show 6 ≤ m + 7 by omega, show 5 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega,
      show 2 ≤ m + 7 by omega, show 1 ≤ m + 7 by omega, if_true,
      show m + 7 ≠ 3 by omega, show m + 7 ≠ 2 by omega, show m + 7 ≠ 1 by omega, if_false,
      show m + 7 - 6 = m + 1 by omega, show m + 7 - 5 = m + 2 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 1 = m + 6 by omega]
    rw [hq, hq, hq, hq, hq, hq]
    have h5 : f (m + 5) = f (m + 1) := shift (m + 1)
    have h6 : f (m + 6) = f (m + 2) := shift (m + 2)
    have h7 : f (m + 7) = f (m + 3) := shift (m + 3)
    rw [h5, h6, h7]
    push_cast
    ring

lemma f_complex (n : ℕ) : ((f n : ℤ) : ℂ) = (1 + (-1) ^ n) * (1 + 4 * Complex.I ^ n) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hI : Complex.I ^ (4 * q + r) = Complex.I ^ r := by
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hm : (-1 : ℂ) ^ (4 * q + r) = (-1) ^ r := by
    rw [pow_add, pow_mul]; norm_num
  rw [hI, hm]
  unfold f
  interval_cases r <;> simp [show (4 * q + 0) % 4 = 0 by omega, show (4 * q + 1) % 4 = 1 by omega,
    show (4 * q + 2) % 4 = 2 by omega, show (4 * q + 3) % 4 = 3 by omega] <;> ring_nf <;>
    simp [Complex.I_sq, pow_three] <;> ring

/-- Berselli's closed form `a(n) = (9·3^n + 4n + 1 - (1 + (-1)^n)(1 + 4 i^n))/32`. -/
theorem berselli (n : ℕ) : (comparison n : ℂ) =
    (9 * 3 ^ n + 4 * n + 1 - (1 + (-1) ^ n) * (1 + 4 * Complex.I ^ n)) / 32 := by
  rw [← f_complex]
  have h := closed n
  have h' : ((32 * (comparison n : ℤ) : ℤ) : ℂ) = ((9 * 3 ^ n + 4 * n + 1 - f n : ℤ) : ℂ) := by
    rw [h]
  push_cast at h'
  linear_combination h' / 32

end OMA.A193418C2New

theorem OMA.solution : type_of% @OMA.S_oeis_a193418_c2.main :=
  ⟨parent_main, OMA.A193418C2New.gf, fun n _ => OMA.A193418C2New.berselli n⟩
