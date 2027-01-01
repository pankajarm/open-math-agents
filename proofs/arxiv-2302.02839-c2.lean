import OMAStatements.S_arxiv_2302_02839_c2
import Mathlib

/-
Route: `δ ≤ exp (δ - 1)` gives `e_n ≤ e_0 exp (-∑_{l<n} (1 - δ_l))`, and the partial sums of a
nonnegative non-summable series tend to infinity. Conversely, for `e_n = ∏_{l<n} δ_l` the Weierstrass
inequality `∏ (1 - x_l) ≥ 1 - ∑ x_l` on a tail with `∑ x_l < 1/2` keeps `e_n ≥ e_N / 2`.
-/

namespace K2_arxiv_2302_02839

open Filter Topology Finset

lemma bound (δ e : ℕ → ℝ) (hδ : ∀ l, 0 ≤ δ l ∧ δ l ≤ 1) (he : ∀ l, 0 ≤ e l)
    (hred : ∀ l, e (l + 1) ≤ δ l * e l) (n : ℕ) :
    e n ≤ e 0 * Real.exp (-(∑ l ∈ range n, (1 - δ l))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : δ n ≤ Real.exp (δ n - 1) := by
      have := Real.add_one_le_exp (δ n - 1); linarith
    have hB : 0 ≤ e 0 * Real.exp (-(∑ l ∈ range n, (1 - δ l))) :=
      mul_nonneg (he 0) (Real.exp_pos _).le
    calc e (n + 1) ≤ δ n * e n := hred n
      _ ≤ δ n * (e 0 * Real.exp (-(∑ l ∈ range n, (1 - δ l)))) :=
          mul_le_mul_of_nonneg_left ih (hδ n).1
      _ ≤ Real.exp (δ n - 1) * (e 0 * Real.exp (-(∑ l ∈ range n, (1 - δ l)))) :=
          mul_le_mul_of_nonneg_right h1 hB
      _ = e 0 * Real.exp (-(∑ l ∈ range (n + 1), (1 - δ l))) := by
          rw [sum_range_succ, mul_left_comm, ← Real.exp_add]
          congr 2; ring

lemma part1 (δ e : ℕ → ℝ) (hδ : ∀ l, 0 ≤ δ l ∧ δ l ≤ 1) (he : ∀ l, 0 ≤ e l)
    (hred : ∀ l, e (l + 1) ≤ δ l * e l) (hns : ¬ Summable (fun l => 1 - δ l)) :
    Tendsto e atTop (𝓝 0) := by
  have hS : Tendsto (fun n => ∑ l ∈ range n, (1 - δ l)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun l => by linarith [(hδ l).2])).1 hns
  have hU : Tendsto (fun n => e 0 * Real.exp (-(∑ l ∈ range n, (1 - δ l)))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hS).const_mul (e 0)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU he (bound δ e hδ he hred)

lemma weierstrass (x : ℕ → ℝ) (hx : ∀ l, 0 ≤ x l ∧ x l ≤ 1) (m : ℕ) :
    1 - ∑ l ∈ range m, x l ≤ ∏ l ∈ range m, (1 - x l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, prod_range_succ]
    have h1 : 0 ≤ 1 - x m := by linarith [(hx m).2]
    have hS : 0 ≤ ∑ l ∈ range m, x l := sum_nonneg fun l _ => (hx l).1
    nlinarith [mul_le_mul_of_nonneg_right ih h1, (hx m).1]

lemma part2 (δ : ℕ → ℝ) (hδ : ∀ l, 0 < δ l ∧ δ l < 1) (hs : Summable (fun l => 1 - δ l)) :
    ∃ e : ℕ → ℝ, (∀ l, 0 < e l) ∧ (∀ l, e (l + 1) = δ l * e l) ∧
      ¬ Tendsto e atTop (𝓝 0) := by
  set x : ℕ → ℝ := fun l => 1 - δ l with hxdef
  have hx : ∀ l, 0 ≤ x l ∧ x l ≤ 1 := fun l => ⟨by simp [x]; linarith [(hδ l).2],
    by simp [x]; linarith [(hδ l).1]⟩
  obtain ⟨N, hN⟩ : ∃ N, ∑' k, x (k + N) < 1 / 2 :=
    ((tendsto_sum_nat_add x).eventually (gt_mem_nhds (by norm_num))).exists
  let e : ℕ → ℝ := fun n => ∏ l ∈ range n, δ l
  have hpos : ∀ n, 0 < e n := fun n => prod_pos fun l _ => (hδ l).1
  refine ⟨e, hpos, fun l => by simp [e, prod_range_succ, mul_comm], ?_⟩
  have hlow : ∀ m, e N / 2 ≤ e (N + m) := by
    intro m
    have hsplit : e (N + m) = e N * ∏ l ∈ range m, δ (N + l) := by
      simp only [e]; rw [prod_range_add]
    have hsum : ∑ l ∈ range m, x (N + l) ≤ ∑' k, x (k + N) := by
      have hsN : Summable (fun k => x (k + N)) := (summable_nat_add_iff N).2 hs
      calc ∑ l ∈ range m, x (N + l) = ∑ l ∈ range m, x (l + N) := by
            simp only [add_comm]
        _ ≤ ∑' k, x (k + N) := hsN.sum_le_tsum _ (fun k _ => (hx (k + N)).1)
    have hW := weierstrass (fun l => x (N + l)) (fun l => hx (N + l)) m
    have hprod : ∏ l ∈ range m, (1 - x (N + l)) = ∏ l ∈ range m, δ (N + l) := by
      simp [x]
    rw [hsplit]
    have hP : 1 / 2 ≤ ∏ l ∈ range m, δ (N + l) := by linarith
    nlinarith [hpos N]
  intro ht
  have hev := ht.eventually (gt_mem_nhds (half_pos (hpos N)))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  have h1 := hM (N + M) (by omega)
  have h2 := hlow M
  linarith

end K2_arxiv_2302_02839

open K2_arxiv_2302_02839 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839_c2.main :=
  ⟨part1, part2⟩
