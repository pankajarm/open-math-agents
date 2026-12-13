import OMAStatements.S_mo_226845
import Mathlib
-- Credit: @pankajarm

lemma OMA.mo226845_cs (lam c : ℕ → ℝ) (S : Finset ℕ) (h : ∀ k, 0 ≤ lam k) :
    (∑ k ∈ S, Real.sqrt (1 + lam k) * (c k) ^ 2) ^ 2 ≤
      (∑ k ∈ S, (c k) ^ 2) * (∑ k ∈ S, (1 + lam k) * (c k) ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq S (fun k => |c k|) (fun k => Real.sqrt (1 + lam k) * |c k|)
  have e1 : ∑ k ∈ S, |c k| * (Real.sqrt (1 + lam k) * |c k|) = ∑ k ∈ S, Real.sqrt (1 + lam k) * (c k) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← sq_abs (c k)]; ring
  have e2 : ∑ k ∈ S, |c k| ^ 2 = ∑ k ∈ S, (c k) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sq_abs]
  have e3 : ∑ k ∈ S, (Real.sqrt (1 + lam k) * |c k|) ^ 2 = ∑ k ∈ S, (1 + lam k) * (c k) ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h1 : 0 ≤ 1 + lam k := by linarith [h k]
    rw [mul_pow, Real.sq_sqrt h1, sq_abs]
  rw [e1, e2, e3] at this
  exact this

lemma OMA.mo226845_int (ε : ℝ) (h0 : 0 < ε) : ∫ x in ε..1, (1 : ℝ) ^ 2 / x = -Real.log ε := by
  simp only [one_pow]
  rw [integral_one_div_of_pos h0 one_pos, one_div, Real.log_inv]

lemma OMA.mo226845_term (n : ℝ) (hn : 0 < n) :
    n * (2 * Real.sqrt 2 / n) ^ 2 / 4 = 2 / n := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, mul_pow, h2]
  field_simp
  ring

lemma OMA.mo226845_ns : ¬ Summable (fun m : ℕ =>
      ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2) := by
  intro hs
  have hh : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hs.div_const 4)
    have hpos : (0:ℝ) < ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    show 1 / ((m : ℝ) + 1) ≤ ((2 * m + 1 : ℕ) : ℝ) * (2 * Real.sqrt 2 / ((2 * m + 1 : ℕ) : ℝ)) ^ 2 / 4
    rw [OMA.mo226845_term _ hpos]
    have hc : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [hc]
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h3 : Summable (fun m : ℕ => 1 / ((↑(m + 1) : ℝ))) := by
    refine hh.congr (fun m => ?_)
    push_cast; rfl
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

theorem OMA.solution : type_of% @OMA.S_mo_226845.main := by
  refine ⟨fun lam c S h => OMA.mo226845_cs lam c S h, ⟨fun ε h0 _ => OMA.mo226845_int ε h0, ?_⟩,
    OMA.mo226845_ns⟩
  intro M
  refine ⟨Real.exp (-(|M| + 1)), Real.exp_pos _, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]; linarith [abs_nonneg M]
  · rw [OMA.mo226845_int _ (Real.exp_pos _), Real.log_exp]
    linarith [le_abs_self M]
