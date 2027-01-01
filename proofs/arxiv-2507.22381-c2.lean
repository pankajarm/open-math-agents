import OMAStatements.S_arxiv_2507_22381_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2507_22381_c2

private lemma ode (n : ℕ) : oscillator (2*(n:ℝ)) (hermite n) := by
  intro k
  induction n generalizing k with
  | zero => cases k <;> simp [hermite]
  | succ n ih =>
    cases k with
    | zero => rw [hermite,hermite]; push_cast; ring
    | succ k =>
      rw [hermite,hermite,ih]
      push_cast
      ring

private lemma lead (n : ℕ) : hermite n n ≠ 0 := by
  induction n with
  | zero => simp [hermite]
  | succ n ih =>
    rw [hermite]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])) ih

private lemma above {n k : ℕ} (hk : n < k) : hermite n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rw [hermite]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [hermite,ih (by omega),mul_zero]

private lemma terminateJet {n : ℕ} {d : ℕ → ℝ} (eqn : oscillator (2*(n:ℝ)) d)
    (dec : decays d) {k : ℕ} (hk : n < k) : d k = 0 := by
  by_contra h
  obtain ⟨N,hN⟩ := dec _ (abs_pos.mpr h)
  have grow (i : ℕ) : |d k| ≤ |d (k + 2*i)| := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : (n : ℝ) + 1 ≤ ((k + 2*i : ℕ) : ℝ) := by
        exact_mod_cast (show n+1 ≤ k+2*i by omega)
      rw [show k + 2*(i+1) = k+2*i+2 by omega,eqn,abs_mul]
      refine ih.trans (le_mul_of_one_le_left (abs_nonneg _) ?_)
      exact le_trans (by linarith) (le_abs_self _)
  exact (hN _ (show N ≤ k+2*N by omega)).not_ge (grow N)

private lemma identify {n : ℕ} {d : ℕ → ℝ} (eqn : oscillator (2*(n:ℝ)) d)
    (dec : decays d) : ∀ k, d k = d n / hermite n n * hermite n k := by
  have top (k : ℕ) (hk : n ≤ k) : d k = d n / hermite n n * hermite n k := by
    rcases hk.eq_or_lt with rfl|he
    · rw [div_mul_cancel₀ _ (lead _)]
    · rw [above he, mul_zero, terminateJet eqn dec he]
  suffices h : ∀ j k : ℕ, n ≤ k+j → d k = d n / hermite n n * hermite n k from
    fun k => h n k (by omega)
  intro j
  induction j with
  | zero => exact top
  | succ j ih =>
    intro k hk
    by_cases hkn : n ≤ k
    · exact top k hkn
    have hh := ih (k+2) (by omega)
    rw [eqn,ode n k,mul_left_comm (d n / hermite n n)] at hh
    have lt : (k : ℝ) < (n : ℝ) := by exact_mod_cast (show k < n by omega)
    exact mul_left_cancel₀ (by linarith : 2*(k:ℝ)-2*n ≠ 0) hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381_c2.main := by
  intro n E d eqn dec nz
  constructor
  · intro h
    rw [show E = 2*(n:ℝ) by linarith] at eqn
    have id := identify eqn dec
    refine ⟨_, ?_, id⟩
    intro hz
    obtain ⟨k,hk⟩ := nz
    exact hk (by rw [id k,hz,zero_mul])
  · rintro ⟨c,hc,he⟩
    have dn : d n ≠ 0 := by rw [he n]; exact mul_ne_zero hc (lead n)
    have eq := eqn n
    rw [he (n+2),above (by omega),mul_zero] at eq
    have := (mul_eq_zero.mp eq.symm).resolve_right dn
    linarith
