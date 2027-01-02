import OMAStatements.S_mo_121589_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_mo_121589_c2

namespace DoiCalc

variable {R : Type} [CommRing R] (p q : R →+* ℂ) (g : SL R)

private def adj : SL R :=
  ⟨g.d, -g.b, -g.c, g.a, by rw [neg_mul_neg, mul_comm g.d, g.unit]⟩

private noncomputable def pull (M : Form) : Form :=
  ⟨eval M (p g.a) (p g.c) (q g.a) (q g.c),
   eval M (p g.a) (p g.c) (q g.b) (q g.d),
   eval M (p g.b) (p g.d) (q g.a) (q g.c),
   eval M (p g.b) (p g.d) (q g.b) (q g.d)⟩

private lemma pull_eval (M : Form) (x y u v : ℂ) :
    eval (pull p q g M) x y u v =
      eval M (p g.a*x+p g.b*y) (p g.c*x+p g.d*y)
             (q g.a*u+q g.b*v) (q g.c*u+q g.d*v) := by
  simp only [pull, eval]
  ring

private lemma unitMap : p g.a * p g.d - p g.b * p g.c = 1 := by
  simpa only [map_sub, map_mul, map_one] using congrArg p g.unit

set_option maxHeartbeats 1000000 in
private lemma pull_det (M : Form) : det (pull p q g M) = det M := by
  calc
    _ = det M * (p g.a * p g.d - p g.b * p g.c) *
        (q g.a * q g.d - q g.b * q g.c) := by
      simp only [det, pull, eval]
      ring
    _ = _ := by rw [unitMap, unitMap, mul_one, mul_one]

private noncomputable def act {t : ℂ} (M : shell p q t) : shell p q t := by
  refine ⟨pull p q g M.val, (pull_det p q g _).trans M.property.1, ?_⟩
  intro x y
  rw [pull_eval]
  simpa only [map_add, map_mul] using M.property.2 (g.a*x+g.b*y) (g.c*x+g.d*y)

private lemma first (x y : ℂ) :
    p g.a*(p g.d*x + p (-g.b)*y) + p g.b*(p (-g.c)*x+p g.a*y) = x := by
  rw [map_neg, map_neg]
  linear_combination x * unitMap p g

private lemma second (x y : ℂ) :
    p g.c*(p g.d*x + p (-g.b)*y) + p g.d*(p (-g.c)*x+p g.a*y) = y := by
  rw [map_neg, map_neg]
  linear_combination y * unitMap p g

private lemma left {t : ℂ} (M : shell p q t) :
    act p q (adj g) (act p q g M) = M := by
  apply Subtype.ext
  have he : ∀ x y u v, eval (pull p q (adj g) (pull p q g M.val)) x y u v =
      eval M.val x y u v := by
    intro x y u v
    rw [pull_eval, pull_eval]
    simp only [adj, first, second]
  change pull p q (adj g) (pull p q g M.val) = M.val
  generalize pull p q (adj g) (pull p q g M.val) = N at *
  have ha := he 1 0 1 0
  have hb := he 1 0 0 1
  have hc := he 0 1 1 0
  have hd := he 0 1 0 1
  simp [eval] at ha hb hc hd
  exact (show ∀ A B : Form, A.a = B.a → A.b = B.b → A.c = B.c → A.d = B.d → A = B from
    by intro A B; cases A; cases B; simp +contextual) N M.val ha hb hc hd

private noncomputable def perm (t : ℂ) : shell p q t ≃ shell p q t where
  toFun := act p q g
  invFun := act p q (adj g)
  left_inv := left p q g
  right_inv := by
    intro M
    have h : adj (adj g) = g := by cases g; simp [adj]
    simpa only [h] using left p q (adj g) M

end DoiCalc

open DoiCalc

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_121589_c2.main := by
  intro R _ p q g z w hz hw
  have changeVars (t : ℂ) (M : shell p q t) :
      eval ((perm p q g t) M).val z 1 w 1 =
        den p g z * den q g w * eval M.val (mob p g z) 1 (mob q g w) 1 := by
    change eval (pull p q g M.val) _ _ _ _ = _
    rw [pull_eval]
    simp only [mul_one]
    change eval M.val (p g.a*z+p g.b) (den p g z) (q g.a*w+q g.b) (den q g w) = _
    rw [show p g.a*z+p g.b = mob p g z * den p g z from (div_mul_cancel₀ _ hz).symm,
        show q g.a*w+q g.b = mob q g w * den q g w from (div_mul_cancel₀ _ hw).symm]
    unfold eval
    ring
  refine ⟨fun t => ⟨perm p q g t, changeVars t⟩, ?_⟩
  have coeff (D m k : ℕ) :
      omega p q D m k (mob p g z) (mob q g w) =
        (den p g z * den q g w) ^ k * omega p q D m k z w := by
    unfold omega
    rw [← (perm p q g (-(m : ℂ) / D)).tsum_eq
      (fun M => (eval M.val z 1 w 1 ^ k)⁻¹), ← tsum_mul_left]
    apply tsum_congr
    intro M
    rw [changeVars, mul_pow (den p g z * den q g w) _ k, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k
      (mul_ne_zero hz hw)), one_mul]
  refine ⟨coeff, ?_⟩
  intro D k τ
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [coeff]
  ring
