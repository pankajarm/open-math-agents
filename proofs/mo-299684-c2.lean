import OMAStatements.S_mo_299684_c2
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_299684_c2 Filter Topology
noncomputable section

private lemma expoNorm (L : ℕ → ℝ) (i : ℕ × ℕ) (z : ℂ) :
    ‖expo L i z‖ = Real.exp (-((z.re + i.2) * L i.1)) := by
  simp [expo, Complex.norm_exp, Complex.mul_re]

private lemma orbitLog (L : ℕ → ℝ) (hL : ∀ p, 0 < L p)
    (hE : ∀ s : ℝ, 1 < s → Summable fun i => ‖expo L i s‖)
    (hT : ∀ s : ℝ, 1 < s → Summable (term L s))
    (s : ℝ) (hs : 1 < s) :
    logDeriv (selberg L) s = ∑' i, term L s i := by
  let a := (1+s)/2
  let U := {z : ℂ | a < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : (s : ℂ) ∈ U := by
    change a < (s : ℂ).re
    rw [Complex.ofReal_re]
    dsimp [a]; linarith
  let f := fun (i : ℕ × ℕ) (z : ℂ) => 1 + -expo L i z
  have hf (i : ℕ × ℕ) : f i s ≠ 0 := by
    have h : ‖expo L i s‖ < 1 := by
      rw [expoNorm, Complex.ofReal_re, Real.exp_lt_one_iff]
      have : 0 < s := by linarith
      have := hL i.1
      exact neg_lt_zero.mpr (by positivity)
    change 1 + -expo L i s ≠ 0
    rw [← sub_eq_add_neg, sub_ne_zero]
    intro he; rw [← he, norm_one] at h; exact lt_irrefl _ h
  have hprod : MultipliableLocallyUniformlyOn f U := by
    refine Summable.multipliableLocallyUniformlyOn_one_add
      (f := fun i z => -expo L i z) hU (hE a (by dsimp [a]; linarith))
      (.of_forall fun i z hz => ?_) (fun i => ?_)
    · rw [norm_neg, expoNorm, expoNorm, Complex.ofReal_re]
      exact Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_of_lt (show a < z.re from hz)) _)
          (hL i.1).le))
    · unfold expo
      fun_prop
  have hne : ∏' i, f i s ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (f := fun i => -expo L i s) hf
      (by simpa using hE s hs)
  have ht (i : ℕ × ℕ) : logDeriv (f i) s = term L s i := by
    have hd := (((((hasDerivAt_id' (s : ℂ)).add_const (i.2 : ℂ)).mul_const
      (L i.1 : ℂ)).neg.cexp).neg.const_add (1 : ℂ))
    rw [logDeriv_apply]
    have hd' : deriv (f i) s = -(expo L i s * -(1 * (L i.1 : ℂ))) := hd.deriv
    rw [hd']
    simp only [term, f, expo, sub_eq_add_neg, one_mul, mul_neg, neg_neg]
    ring
  have hd (i) : DifferentiableOn ℂ (f i) U := by
    dsimp [f, expo]
    fun_prop
  have hm : Summable (fun i => logDeriv (f i) s) :=
    (hT s hs).congr fun i => (ht i).symm
  exact (logDeriv_tprod_eq_tsum hU hsU hf hd hm hprod hne).trans (tsum_congr ht)

private def kern (n : ℕ) (x q : ℝ) :=
  ∏ j ∈ Finset.range (n+2), (x + 2^j * q)⁻¹

private lemma kernRec (n : ℕ) (x q : ℝ) (hx : 0 < x) (hq : 0 < q) :
    kern (n+1) x q =
      (kern n x q - kern n x (2*q)) / ((2^(n+2) - 1) * q) := by
  have htop : kern (n+1) x q * (x + 2^(n+2)*q) = kern n x q := by
    unfold kern
    rw [show n+1+2 = n+2+1 by omega, Finset.prod_range_succ, mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
  have hbot : kern (n+1) x q * (x + q) = kern n x (2*q) := by
    unfold kern
    rw [show n+1+2 = n+2+1 by omega, Finset.prod_range_succ', pow_zero, one_mul,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pow_succ, mul_assoc]
  have he : 1 < (2 : ℝ)^(n+2) := one_lt_pow₀ (by norm_num) (by omega)
  rw [eq_div_iff (mul_pos (sub_pos.mpr he) hq).ne', ← htop, ← hbot]
  ring

private lemma dividedTrace (F : ℝ → ℝ) (lam : ℕ → ℝ) (h : ∀ n, 0 < lam n)
    (c : ℝ) (hF : ∀ q : ℝ, 0 < q →
      HasSum (fun i => (lam i + q)⁻¹ - (lam i + 1)⁻¹) (F q - c)) (n : ℕ) :
    ∀ q : ℝ, 0 < q → HasSum (fun i => kern n (lam i) q) (divided F n q) := by
  induction n with
  | zero =>
    intro q hq
    rw [divided, ← sub_sub_sub_cancel_right (F q) (F (2*q)) c]
    refine (((hF q hq).sub (hF (2*q) (by positivity))).div_const q).congr_fun fun i => ?_
    simp only [kern, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one,
      one_mul, sub_sub_sub_cancel_right]
    have := h i
    field_simp
    ring
  | succ n ih =>
    intro q hq
    rw [divided]
    exact (((ih q hq).sub (ih (2*q) (by positivity))).div_const _).congr_fun
      fun i => kernRec n _ _ (h i) hq

theorem OMA.solution : type_of% @OMA.S_mo_299684_c2.main := by
  intro g L lam hL h hE hT hZ htr m
  have hF (q : ℝ) (hq : 0 < q) :
      HasSum (fun i => (lam i + q)⁻¹ - (lam i + 1)⁻¹)
        (corrected g L q - (orbital L 1 - 1)) := by
    have hr : 1 < root q := by
      have : 1 < Real.sqrt (1 + 4*q) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
      unfold root; linarith
    rw [corrected, orbitLog L hL hE hT _ hr]
    convert htr q hq using 1
    unfold orbital
    ring
  have hlim : Tendsto (fun q => ∑' i, kern m (lam i) q)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' i, (lam i)⁻¹ ^ (m+2))) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun q i => kern m (lam i) q)
      (hZ m) (fun i => ?_) ?_
    · rw [show (lam i)⁻¹ ^ (m+2) =
                 ∏ _j ∈ Finset.range (m+2), (lam i)⁻¹ by simp]
      unfold kern
      refine tendsto_finsetProd _ fun j _ => ?_
      have hx : Tendsto (fun q : ℝ => lam i + 2^j * q) (𝓝[>] 0) (𝓝 (lam i)) := by
        have hq : Tendsto (fun q : ℝ => q) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (hq.const_mul ((2 : ℝ)^j)).const_add (lam i)
      exact hx.inv₀ (h i).ne'
    · filter_upwards [self_mem_nhdsWithin] with q hq i
      change 0 < q at hq
      have hi := h i
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ kern m (lam i) q by
        unfold kern; exact Finset.prod_nonneg fun j _ => by positivity)]
      calc
        _ ≤ ∏ _j ∈ Finset.range (m+2), (lam i)⁻¹ := by
          unfold kern
          refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
          exact inv_anti₀ hi (le_add_of_nonneg_right (by positivity))
        _ = _ := by simp
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (dividedTrace _ _ h _ hF m q hq).tsum_eq

end
