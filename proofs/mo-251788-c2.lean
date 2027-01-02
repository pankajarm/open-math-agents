import OMAStatements.S_mo_251788_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
open OMA.S_mo_251788_c2

theorem OMA.solution : type_of% @OMA.S_mo_251788_c2.main := by
  intro k τ
  have per (z : ℂ) : kernel k τ (z+1) = kernel k τ z := by
    unfold kernel
    congr 1
    apply tsum_congr
    intro d
    have h (n : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (n:ℂ)) = 1 := by
      rw [mul_comm, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [mul_add, mul_one, Complex.exp_add, h, mul_one]
  refine ⟨per, ?_⟩
  intro c inversion z hz
  have ne (x : ℂ) (hx : 0 < x.im) : x ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ hx
  have ip (x : ℂ) (hx : 0 < x.im) : 0 < (-1/x).im := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hx (Complex.normSq_pos.mpr (ne x hx))
  have tp (x : ℂ) (hx : 0 < x.im) : 0 < (x+1).im := by simpa
  have nz := ne _ hz
  have np := ne _ (tp z hz)
  let s := -1/z
  let a := -1/(z+1)
  have hs : 0 < s.im := ip z hz
  have ha : 0 < a.im := ip _ (tp z hz)
  have prod : (a+1)*(z+1) = z := by unfold a; field_simp; ring
  have rel : -1/(a+1) + 1 = s := by
    have na := ne _ (tp a ha)
    have hdiv : -1/(a+1) = -(z+1)/z := by
      apply (div_eq_div_iff na nz).2
      rw [neg_mul, one_mul, neg_mul, mul_comm (z+1), prod]
    rw [hdiv]
    unfold s
    field_simp
    ring
  have twice : -1/s = z := by unfold s; field_simp
  have invs := inversion s hs
  rw [twice] at invs
  by_contra h
  have n : kernel k τ s ^ 2 ≠ 0 := by
    intro e
    rw [e, mul_zero] at invs
    exact pow_ne_zero 2 h invs
  have c1 : c = 1 := by
    apply mul_right_cancel₀ n
    rw [one_mul]
    conv_rhs => rw [← rel, per, inversion _ (tp a ha), per]
    have ia : kernel k τ a ^ 2 = c * (z+1)^(2*k+1) * kernel k τ z ^ 2 := by
      simpa only [per] using inversion (z+1) (tp z hz)
    have iz : kernel k τ s ^ 2 = c * z^(2*k+1) * kernel k τ z ^ 2 := inversion z hz
    rw [ia, iz]
    have E := congrArg (fun x : ℂ => x^(2*k+1)) prod
    rw [mul_pow] at E
    linear_combination -(c^2 * kernel k τ z ^ 2) * E
  have hz' : kernel k τ z ^ 2 = -(kernel k τ z ^ 2) := by
    calc
      _ = c * s^(2*k+1) * kernel k τ s ^ 2 := invs
      _ = - (kernel k τ z ^ 2) := by
        unfold s
        rw [inversion z hz, c1, one_mul, one_mul, ← mul_assoc, ← mul_pow,
          div_mul_cancel₀ _ nz, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul]
  apply pow_ne_zero 2 h
  linear_combination hz' / 2
