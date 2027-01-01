import OMAStatements.S_oeis_a336762_c2
import Mathlib

namespace Lane2SqDigitsC2

open OMA.S_oeis_a336762_c2

/-- The digit-square sum for numbers below `216`, by arithmetic. -/
def T (m : ℕ) : ℕ := (m % 6) ^ 2 + (m / 6 % 6) ^ 2 + (m / 36 % 6) ^ 2

theorem step (m : ℕ) : sqDigitSum 6 m = (m % 6) ^ 2 + sqDigitSum 6 (m / 6) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [sqDigitSum]
  · rw [sqDigitSum, Nat.digits_def' (by norm_num) hm, List.map_cons, List.sum_cons]
    rfl

theorem sq_le (m : ℕ) : (m % 6) ^ 2 ≤ 25 := by
  have : m % 6 ≤ 5 := by omega
  calc (m % 6) ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left this 2
    _ = 25 := by norm_num

theorem T_le (m : ℕ) : T m ≤ 75 := by
  have := sq_le m
  have := sq_le (m / 6)
  have := sq_le (m / 36)
  unfold T
  omega

theorem small (m : ℕ) (hm : m < 216) : sqDigitSum 6 m = T m := by
  rw [step, step (m / 6), step (m / 6 / 6)]
  have h0 : m / 6 / 6 / 6 = 0 := by omega
  rw [h0, show m / 6 / 6 = m / 36 by omega]
  simp [sqDigitSum, T, add_assoc]

theorem iter_small : ∀ k x, x < 216 → (sqDigitSum 6)^[k] x = T^[k] x := by
  intro k
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, small x hx]
    exact ih _ (lt_of_le_of_lt (T_le x) (by norm_num))

theorem decrease : ∀ m, 216 ≤ m → sqDigitSum 6 m < m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [step]
    have h1 := sq_le m
    by_cases h : 216 ≤ m / 6
    · have := ih (m / 6) (by omega) h
      omega
    · have := small (m / 6) (by omega)
      have := T_le (m / 6)
      omega

theorem periodic_small (x k : ℕ) (hk : 1 ≤ k) (hx : (sqDigitSum 6)^[k] x = x) : x < 216 := by
  have hp : Function.IsPeriodicPt (sqDigitSum 6) k x := hx
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range k)
    (fun i => (sqDigitSum 6)^[i] x) ⟨0, Finset.mem_range.2 (by omega)⟩
  set y := (sqDigitSum 6)^[i0] x with hy
  set z := (sqDigitSum 6)^[(i0 + k - 1) % k] x with hz
  have hzle : z ≤ y := hmax _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have hSz : sqDigitSum 6 z = y := by
    have e1 : z = (sqDigitSum 6)^[i0 + k - 1] x := by rw [hz, hp.iterate_mod_apply]
    rw [e1, ← Function.iterate_succ_apply' (sqDigitSum 6) (i0 + k - 1) x,
      show (i0 + k - 1).succ = i0 + k by omega, Function.iterate_add_apply, hx]
  have hyl : y < 216 := by
    by_contra hge
    rw [not_lt] at hge
    by_cases hz2 : 216 ≤ z
    · have := decrease z hz2
      omega
    · have := small z (by omega)
      have := T_le z
      omega
  have hxle : x ≤ y := by
    have := hmax 0 (Finset.mem_range.2 (by omega))
    simpa using this
  omega

def cyc : List ℕ := [1, 5, 25, 17, 29, 41, 26, 20, 13]

theorem check_enter : ∀ x < 216, 1 ≤ x → T^[20] x ∈ cyc := by decide +kernel

theorem check_closed : ∀ y ∈ cyc, T y ∈ cyc := by decide

theorem cyc_small : ∀ y ∈ cyc, y < 216 := by decide

theorem closed_iter : ∀ j y, y ∈ cyc → (sqDigitSum 6)^[j] y ∈ cyc := by
  intro j
  induction j with
  | zero => intro y hy; exact hy
  | succ j ih =>
    intro y hy
    rw [Function.iterate_succ_apply]
    apply ih
    rw [small y (cyc_small y hy)]
    exact check_closed y hy

theorem edition_thm :
    sqDigitSum 6 1 = 1 ∧
    (List.range 8).map (fun i => (sqDigitSum 6)^[i] 5) = [5, 25, 17, 29, 41, 26, 20, 13] ∧
    (sqDigitSum 6)^[8] 5 = 5 ∧
    ∀ x k : ℕ, 1 ≤ x → 1 ≤ k → (sqDigitSum 6)^[k] x = x →
      x = 1 ∨ x ∈ [5, 25, 17, 29, 41, 26, 20, 13] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [small 1 (by norm_num)]; decide
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.cons_append]
    rw [iter_small 0 5 (by norm_num), iter_small 1 5 (by norm_num), iter_small 2 5 (by norm_num),
      iter_small 3 5 (by norm_num), iter_small 4 5 (by norm_num), iter_small 5 5 (by norm_num),
      iter_small 6 5 (by norm_num), iter_small 7 5 (by norm_num)]
    decide
  · rw [iter_small 8 5 (by norm_num)]; decide
  · intro x k hx hk hper
    have hsm := periodic_small x k hk hper
    have hp : Function.IsPeriodicPt (sqDigitSum 6) k x := hper
    have h20 : Function.IsPeriodicPt (sqDigitSum 6) (20 * k) x := hp.const_mul 20
    have hin : (sqDigitSum 6)^[20] x ∈ cyc := by
      rw [iter_small 20 x hsm]; exact check_enter x hsm hx
    have hx' : x ∈ cyc := by
      have e : x = (sqDigitSum 6)^[20 * k - 20] ((sqDigitSum 6)^[20] x) := by
        rw [← Function.iterate_add_apply, show 20 * k - 20 + 20 = 20 * k by omega]
        exact h20.symm
      rw [e]
      exact closed_iter _ _ hin
    simp only [cyc, List.mem_cons] at hx'
    rcases hx' with h | h
    · exact Or.inl h
    · right; simpa using h

end Lane2SqDigitsC2

theorem OMA.solution : type_of% @OMA.S_oeis_a336762_c2.main := Lane2SqDigitsC2.edition_thm
