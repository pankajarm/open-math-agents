import OMAStatements.S_arxiv_2212_11461_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2212_11461_c2

private theorem delay (P : ℕ → ℝ → Prop)
    (pos : ∀ n t, P n t → 0 ≤ t)
    (step : ∀ n : ℕ, 0 < n → ∀ t, P (n+1) t →
      ∃ s, P n s ∧ s < t ∧ 1 ≤ (n:ℝ)*(t-s))
    (k : ℕ) (t : ℝ) (h : P (2^k) t) : (k:ℝ) ≤ 2*t := by
  induction k generalizing t with
  | zero => simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (pos _ _ h)
  | succ k ih =>
    let N : ℕ := 2^k
    have hn : 0 < N := Nat.pow_pos (by decide)
    have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
    have inner : ∀ j : ℕ, j ≤ N → ∀ s, P (N+j) s →
        (N:ℝ)*k + j ≤ 2*N*s := by
      intro j
      induction j with
      | zero =>
        intro _ s hs
        have hh := mul_le_mul_of_nonneg_left (ih s hs) hn'.le
        rw [Nat.cast_zero]
        linarith
      | succ j hj =>
        intro H s hs
        obtain ⟨u,hu,lt,gu⟩ := step (N+j) (by omega) s hs
        have bound : ((N+j:ℕ):ℝ) ≤ 2*N := by
          exact_mod_cast (show N+j ≤ 2*N by omega)
        have big := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr lt.le)
        rw [Nat.cast_succ]
        linarith [hj (by omega) u hu]
    rw [show (2:ℕ)^(k+1) = N+N by rw [pow_succ]; dsimp [N]; omega] at h
    apply le_of_mul_le_mul_left _ hn'
    rw [Nat.cast_succ]
    linarith [inner N le_rfl t h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461_c2.main := by
  intro I d R T M r ω ξ _ hR _ hM bound transport esc K hK i t ht he
  obtain ⟨hr, hw⟩ := transport i t ht he
  rw [hw, abs_mul, abs_pow, abs_of_nonneg hr]
  by_cases zero : ξ i = 0
  · rw [zero, abs_zero,zero_mul]
    exact mul_nonneg hM (pow_nonneg (mul_nonneg hR.le (pow_nonneg (by norm_num) _)) _)
  have cap : r i t ≤ R*2^((2:ℕ)^K) := by
    by_contra! h
    let P := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ s < T ∧ R*2^n < r i s
    have step : ∀ n : ℕ, 0 < n → ∀ u, P (n+1) u →
        ∃ v, P n v ∧ v < u ∧ 1 ≤ (n:ℝ)*(u-v) := by
      intro n hn u hu
      obtain ⟨v,hv,hvu,hb,hg⟩ := esc i zero n hn u hu.1 hu.2.1 hu.2.2
      exact ⟨v,⟨hv,hvu.trans hu.2.1,hb⟩,hvu,hg⟩
    have late := delay P (fun _ _ h => h.1) step K t ⟨ht,he,h⟩
    linarith
  exact mul_le_mul (bound i) (pow_le_pow_left₀ hr cap _) (pow_nonneg hr _) hM
