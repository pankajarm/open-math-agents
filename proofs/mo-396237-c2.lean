import OMAStatements.S_mo_396237_c2
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_396237_c2

private lemma improve_bound (r F : ℝ → ℝ) (comp : Comparison r F)
    (recursion : ∀ δ : ℝ, 0 < δ → ∃ N : ℝ, ∀ t ≥ N, t * |r t| ≤ F t + δ * t)
    (ε L d c : ℝ) (hL : 0 < L) (hd : 0 < d) (hc : 0 < c)
    (saving : 2 * c * L = d * (ε / 2))
    (blocks : ∀ a ≥ (0 : ℝ), ∃ u ≥ a, u + d ≤ a + L ∧
      ∀ v ∈ Set.Icc u (u + d), |r v| ≤ ε / 2)
    (B : ℝ) (hB : ε ≤ B) (bound : TailBound r B) : TailBound r (B - c) := by
  obtain ⟨N, hN, hb⟩ := bound
  have upper (x y : ℝ) (hx : N ≤ x) (hy : x ≤ y) : F y - F x ≤ (y - x) * B :=
    comp x y B (hN.trans hx) hy (fun s hs => hb s (hx.trans hs.1))
  have step (x : ℝ) (hx : N ≤ x) : F (x + L) - F x ≤ L * (B - 2 * c) := by
    obtain ⟨u, hu, hu', hsmall⟩ := blocks x (hN.trans hx)
    have left := upper x u hx hu
    have mid := comp u (u+d) (ε/2) ((hN.trans hx).trans hu) (by linarith) hsmall
    have right := upper (u+d) (x+L) (by linarith) hu'
    linarith only [left, mid, right, saving, mul_le_mul_of_nonneg_left hB hd.le]
  have count (n : ℕ) : F (N + n * L) - F N ≤ (n : ℝ) * L * (B - 2 * c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step (N + n * L) (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le))
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      linarith only [ih, h]
  let C := F N - N * B + 2 * c * (N + L)
  have total (t : ℝ) (ht : N ≤ t) : F t ≤ t * (B - 2 * c) + C := by
    let n := ⌊(t - N) / L⌋₊
    have lo : (n : ℝ) * L ≤ t - N :=
      (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hL.le))
    have hi : t - N < ((n : ℝ) + 1) * L :=
      (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
    have rest := upper (N + n * L) t
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hL.le)) (by linarith)
    dsimp [C]
    linarith only [count n, rest, mul_lt_mul_of_pos_left hi hc]
  obtain ⟨M, hm⟩ := recursion (c / 2) (by linarith)
  refine ⟨max (max N M) (max 1 (C / (c / 2))), ?_, ?_⟩
  · exact hN.trans ((le_max_left _ _).trans (le_max_left _ _))
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht
  obtain ⟨htN, htM⟩ := max_le_iff.mp ht₁
  obtain ⟨htpos, hC⟩ := max_le_iff.mp ht₂
  have hC' := (div_le_iff₀ (show 0 < c / 2 by linarith)).mp hC
  apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
  linarith only [total t htN, hm t htM, hC']

theorem OMA.solution : type_of% @OMA.S_mo_396237_c2.main := by
  rintro r F ⟨B, hb⟩ comp recursion small ε he
  obtain ⟨L, d, hL, hd, blocks⟩ := small (ε / 2) (by linarith)
  let c := d * (ε / 2) / (2 * L)
  have hc : 0 < c := div_pos (mul_pos hd (by linarith)) (by linarith)
  have saving : 2 * c * L = d * (ε / 2) := by
    rw [mul_assoc, mul_left_comm]
    exact div_mul_cancel₀ _ (by linarith)
  by_contra bad
  have lower (A : ℝ) (ha : TailBound r A) : ε < A := by
    by_contra! h
    obtain ⟨N, hN, bound⟩ := ha
    exact bad ⟨N, hN, fun t ht => (bound t ht).trans h⟩
  have iterate (n : ℕ) : TailBound r (B - (n : ℝ) * c) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact improve_bound r F comp recursion ε L d c hL hd hc saving blocks _
        (lower _ ih).le ih
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - ε) / c)
  linarith only [lower _ (iterate n), (div_lt_iff₀ hc).mp hn]
