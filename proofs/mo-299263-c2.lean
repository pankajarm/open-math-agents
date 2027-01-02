import OMAStatements.S_mo_299263_c2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_299263_c2 Filter
open scoped Matrix Matrix.Norms.Frobenius Topology
private lemma unitBlock (r : ℝ) : ∃ U : Block, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Q r = (1 + r ^ 2) • (U * P * Uᴴ) := by
  let A : Block := !![1,r;r,-1]
  let c := (Real.sqrt (1+r^2))⁻¹
  have hc : c * c * (1+r^2) = 1 := by
    unfold c
    rw [← sq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have sa : Aᴴ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have aa : A * A = (1+r^2) • (1:Block) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.real_smul] <;> ring
  have apa : A * P * A = Q r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,P,Q, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨c • A, ?_⟩
  have ss : (c • A)ᴴ = c • A := by rw [Matrix.conjTranspose_smul, sa, star_trivial]
  rw [ss, Matrix.smul_mul, Matrix.mul_smul, aa, smul_smul, smul_smul,
    hc, one_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, apa,
    smul_smul, smul_smul, mul_assoc, mul_comm (1+r^2), hc, one_smul]
  exact ⟨rfl,rfl,rfl⟩

private lemma finiteBlock (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (R A : ℕ → Block)
    (h : ∀ n, A n * R n = R n * A n) (s : Finset ℕ) :
    (∑ n ∈ s, lp.single (E := fun _ : ℕ => Block) 2 n (A n)) ∈ comm t R := by
  refine ⟨∑ n ∈ s, ‖A n‖ / t n, fun n => ?_⟩
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
  by_cases hn : n ∈ s
  · rw [if_pos hn]
    refine ⟨(div_le_iff₀ (ht n)).mp ?_,h n⟩
    exact Finset.single_le_sum (f := fun k => ‖A k‖ / t k)
      (fun k _ => div_nonneg (norm_nonneg _) (ht k).le) hn
  · rw [if_neg hn, norm_zero, zero_mul, mul_zero]
    exact ⟨mul_nonneg (Finset.sum_nonneg fun k _ =>
      div_nonneg (norm_nonneg _) (ht k).le) (ht n).le,rfl⟩

private lemma stillCommutes {t : ℕ → ℝ} {R : ℕ → Block} {x : H}
    (h : x ∈ closure (comm t R)) (n : ℕ) : x n * R n = R n * x n := by
  have he : Continuous (fun w : H => w n) := (lp.lipschitzWith_one_eval 2 n).continuous
  have hc : IsClosed {w : H | w n * R n = R n * w n} :=
    isClosed_eq (he.mul continuous_const) (continuous_const.mul he)
  exact closure_minimal (fun _ hw => (hw.choose_spec n).2) hc h

private lemma vanish (y : H) (i j : Fin 2) :
    Tendsto (fun n => y n i j) atTop (𝓝 0) := by
  have h : Tendsto (fun n => y n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have a := (lp.hasSum_single (by norm_num) y).summable.tendsto_atTop_zero.norm
    simpa only [lp.norm_single (by norm_num : (0:ENNReal) < 2), norm_zero] using a
  exact ((continuous_id.matrix_elem i j).tendsto (0:Block)).comp h

private def swapBlock : Block := !![0,1;1,0]

private lemma obstruction (r : ℝ) (hr : 0 < r) (x y : Block)
    (h : x * P = P * x) (k : y * Q r = Q r * y) (e : x+y = r • swapBlock) :
    y 0 0 - y 1 1 = 1 - ((r^2:ℝ):ℂ) := by
  have a := congrArg (fun b : Block => b 0 1) h
  have b := congrArg (fun b : Block => b 0 1) k
  have c := congrArg (fun b : Block => b 0 1) e
  simp [P, Q, swapBlock, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul] at a b c
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  apply mul_left_cancel₀ hr'
  rw [Complex.ofReal_pow]
  linear_combination b - ((r:ℂ)^2 - 1) * (c+a)

theorem OMA.solution : type_of% @OMA.S_mo_299263_c2.main := by
  intro t ht hs
  refine ⟨fun n => unitBlock (t n),?_⟩
  have hz : Memℓp (fun n => t n • swapBlock) 2 := by
    apply memℓp_gen
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (ht _), mul_pow] using
      hs.mul_right (‖swapBlock‖^2)
  let z : H := ⟨fun n => t n • swapBlock,hz⟩
  have lim : z ∈ closure (sums t) := by
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num) z)
    refine Eventually.of_forall fun s => ?_
    let d : ℕ → Block := fun n => !![-1,0;0,-(t n:ℂ)^2]
    have hd (n) : d n * P = P * d n := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d,P,Matrix.mul_apply,Fin.sum_univ_two]
    refine ⟨_,subset_closure (finiteBlock t ht (fun _ => P) d hd s),
      _,subset_closure (finiteBlock t ht (fun n => Q (t n)) (fun n => Q (t n)) (fun _ => rfl) s),?_⟩
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [← lp.single_add]
    have eq : d n + Q (t n) = t n • swapBlock := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d,Q,swapBlock,Complex.real_smul]
    rw [eq]
  intro h
  rw [h.closure_eq] at lim
  obtain ⟨x,hx,y,hy,e⟩ := lim
  have he (n) : y n 0 0 - y n 1 1 = 1 - (((t n)^2:ℝ):ℂ) :=
    obstruction (t n) (ht n) (x n) (y n) (stillCommutes hx n)
      (stillCommutes hy n) (congrArg (fun w : H => w n) e)
  have h₀ := (vanish y 0 0).sub (vanish y 1 1)
  have h₁ := (tendsto_const_nhds (x := (1:ℂ))).sub hs.tendsto_atTop_zero.ofReal
  have hne := tendsto_nhds_unique (h₀.congr he) h₁
  simp at hne
