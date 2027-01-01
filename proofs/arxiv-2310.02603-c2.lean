import OMAStatements.S_arxiv_2310_02603_c2
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open OMA.S_arxiv_2310_02603_c2 Filter Topology

private lemma redirected (g : Graph) (l : List (ℕ × ℕ × ℕ)) (r : ℝ)
    (T : Graph → ℝ) (h : ∀ G v a b, |T (s(v, a) ::ₘ G) - T (s(v, b) ::ₘ G)| ≤ r) :
    |T (snapshot g false l) - T (snapshot g true l)| ≤ (l.length : ℝ) * r := by
  induction l generalizing T with
  | nil => simp [snapshot]
  | cons e l ih =>
    obtain ⟨v,a,b⟩ := e
    let U := fun G : Graph => T (s(v, b) ::ₘ G)
    have hu : ∀ G i j k, |U (s(i, j) ::ₘ G) - U (s(i, k) ::ₘ G)| ≤ r := by
      intro G i j k
      unfold U
      rw [Multiset.cons_swap s(v, b) s(i, j), Multiset.cons_swap s(v, b) s(i, k)]
      exact h _ _ _ _
    have h₁ := h (snapshot g false l) v a b
    have h₂ := ih U hu
    simp only [snapshot, Bool.false_eq_true, if_false, if_true, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    refine (abs_sub_le _ (U (snapshot g false l)) _).trans ?_
    exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_02603_c2.main := by
  intro m C k D T _ _ _ h
  have bound (n : ℕ) : |risk (D n) (T n) - 1| ≤ m * C * ((k n : ℝ) / Real.sqrt n) := by
    let d := D n
    let x (i : Fin d.size) := T n (snapshot (d.initial i) false (d.tail i))
    let y (i : Fin d.size) := T n (snapshot (d.initial i) true (d.tail i))
    let B : ℝ := m * C * ((k n : ℝ) / Real.sqrt n)
    have hi (i : Fin d.size) : |x i - y i| ≤ B := by
      apply (redirected (d.initial i) (d.tail i) _ (T n) (h n)).trans
      rw [d.count, Nat.cast_mul]
      unfold B
      exact le_of_eq (by ring)
    have centered : risk d (T n) - 1 = ∑ i, d.weight i * (x i - y i) := by
      calc
        _ = risk d (T n) - ∑ i, d.weight i := by rw [d.total]
        _ = _ := by
          unfold risk
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          change d.weight i * (x i + (1 - y i)) - d.weight i = _
          ring
    change |risk d (T n) - 1| ≤ B
    rw [centered]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, d.weight i * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (d.nonneg i)]
        exact mul_le_mul_of_nonneg_left (hi i) (d.nonneg i)
      _ = B := by rw [← Finset.sum_mul, d.total, one_mul]
  refine ⟨bound, fun hk => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hlim := hk.const_mul ((m : ℝ) * C)
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact bound n) hlim
