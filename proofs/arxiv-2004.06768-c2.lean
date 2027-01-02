import OMAStatements.S_arxiv_2004_06768_c2

open OMA.S_arxiv_2004_06768_c2

private theorem cancellation (n : ℕ) :
    first n + second n = cauchy cov cov n + (cov n - weighted n) / 3 := by
  have hswap : ∑ p ∈ n.divisorsAntidiagonal, (p.1 : ℚ) = cov n := by
    refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ (fun p _ => rfl)
    intro p
    exact Nat.swap_mem_divisorsAntidiagonal.symm
  unfold first second weighted
  rw [show ∀ a b c : ℚ, a + (b - c) = b + (a - c) from by intros; ring]
  congr 1
  conv_rhs => arg 1; arg 2; rw [← hswap]
  unfold cov
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hn : (p.1 : ℚ) * p.2 = n := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hn]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768_c2.main := by
  refine ⟨cancellation, ?_⟩
  intro ram
  have hcov : PolynomialQ cov := by
    have eq : cov = (fun n => 1 / 24 * (unitQ n - E₂ n)) := by
      funext n
      unfold E₂
      ring
    rw [eq]
    exact .scale _ (.sub .one .two)
  have hw : PolynomialQ weighted := by
    have eq : weighted = (fun n => 1 / 288 * (E₄ n - cauchy E₂ E₂ n)) := by
      funext n
      have hr := ram n
      have hz : (n : ℚ) * unitQ n = 0 := by
        by_cases h : n = 0 <;> simp [unitQ, h]
      rw [E₂] at hr
      unfold weighted
      linarith
    rw [eq]
    exact .scale _ (.sub .four (.mul .two .two))
  intro blocks
  induction blocks with
  | nil =>
    have eq : attach [] = fun n =>
        cauchy cov cov n + 1 / 3 * (cov n - weighted n) := by
      funext n
      simp only [attach, cancellation]
      ring
    rw [eq]
    exact .add (.mul hcov hcov) (.scale _ (.sub hcov hw))
  | cons x xs ih =>
    cases x
    · exact .mul ih hcov
    · exact .mul ih hw
