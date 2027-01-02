import OMAStatements.S_mo_69381_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open OMA.S_mo_69381_c2

theorem OMA.solution : type_of% @OMA.S_mo_69381_c2.main := by
  have diff (n : ℤ) (a : ℂ) (r : ℝ) :
      HasDerivAt (radial n a) (((n.natAbs:ℝ) * r^(n.natAbs-1)) • a) r :=
    (hasDerivAt_pow n.natAbs r).smul_const a
  have shift (n : ℤ) (a : ℂ) : euler (radial n a) = fun r => (n.natAbs:ℝ) • radial n a r := by
    funext r
    rw [euler,(diff n a r).deriv,radial,smul_smul,smul_smul]
    cases n.natAbs with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one,pow_succ]; congr 1; ring
  have symb (f : ℤ → ℂ) (n : ℤ) : normal f n = (n.natAbs:ℝ) • f n := by
    rw [normal,(diff n (f n) 1).deriv,one_pow,mul_one]
  refine ⟨?_,symb,?_⟩
  · intro n a r
    refine ⟨?_,by simp [radial]⟩
    rw [shift, euler]
    change r • deriv ((n.natAbs:ℝ) • radial n a) r = _
    rw [((diff n a r).const_smul (n.natAbs:ℝ)).deriv,
      smul_comm r (n.natAbs:ℝ), ← (diff n a r).deriv]
    change (n.natAbs:ℝ) • euler (radial n a) r = _
    rw [shift,smul_smul,pow_two]
  intro s f hf
  have weights (n : ℤ) : energy (s+1/2) f n =
      (1 + (n.natAbs:ℝ)^2) * energy (s-1/2) f n := by
    unfold energy
    rw [show s+1/2 = s-1/2+1 by ring, Real.rpow_add_one (by positivity)]
    ring
  have out (n : ℤ) : energy (s-1/2) (normal f) n =
      (n.natAbs:ℝ)^2 * energy (s-1/2) f n := by
    unfold energy
    rw [symb,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    ring
  have pos (n : ℤ) : 0 ≤ energy (s-1/2) f n := by unfold energy; positivity
  have h (n : ℤ) : energy (s-1/2) (normal f) n ≤ energy (s+1/2) f n := by
    rw [weights,out]
    exact mul_le_mul_of_nonneg_right (by linarith) (pos n)
  have hg := Summable.of_nonneg_of_le
    (fun n => by rw [out]; exact mul_nonneg (sq_nonneg _) (pos n)) h hf
  refine ⟨hg,hg.tsum_le_tsum h hf,?_⟩
  intro hz
  rw [← tsum_mul_left]
  refine hf.tsum_le_tsum ?_ (hg.mul_left 2)
  intro n
  by_cases hn : n = 0
  · simp [hn,energy,symb,hz]
  rw [weights,out,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pos n)
  have bound : 1 ≤ (n.natAbs:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  nlinarith
