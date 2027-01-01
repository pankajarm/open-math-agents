import OMAStatements.S_mo_365831_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_365831_c2

private theorem divide (p : List ℂ) (u : ℕ) (hp : p ≠ []) :
    ∃ q : List ℂ, q.length < p.length ∧
      ∀ n : ℕ, evalAt p n - evalAt p u = ((n : ℂ) - u) * evalAt q n := by
  induction p with
  | nil => exact (hp rfl).elim
  | cons a p ih =>
    cases p with
    | nil => exact ⟨[], by simp, by simp [evalAt]⟩
    | cons b p =>
      obtain ⟨q,hq,he⟩ := ih (by simp)
      refine ⟨evalAt (b::p) u :: q, by simpa using hq, ?_⟩
      intro n
      change (a + (n:ℂ)*evalAt (b::p) n) - (a + (u:ℂ)*evalAt (b::p) u) =
        ((n:ℂ)-u)*(evalAt (b::p) u + n*evalAt q n)
      calc
        _ = (n:ℂ)*(evalAt (b::p) n - evalAt (b::p) u) +
              ((n:ℂ)-u)*evalAt (b::p) u := by ring
        _ = _ := by rw [he n]; ring

private theorem roots (p : List ℂ) (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ evalAt p n = 0) :
    ∀ n : ℕ, evalAt p n = 0 := by
  by_cases hp : p = []
  · subst p
    simp [evalAt]
  obtain ⟨u,_,hu⟩ := h 0
  obtain ⟨q,hq,he⟩ := divide p u hp
  have hh : ∀ N : ℕ, ∃ n, N ≤ n ∧ evalAt q n = 0 := by
    intro N
    obtain ⟨n,hn,hz⟩ := h (u+N+1)
    have hc : (n:ℂ) ≠ u := by exact_mod_cast (show n ≠ u by omega)
    have e := he n
    rw [hz, hu, sub_zero] at e
    exact ⟨n, by omega, (mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr hc)⟩
  intro n
  have e := he n
  rw [hu, roots q hh n, mul_zero, sub_zero] at e
  exact e
termination_by p.length

theorem OMA.solution : type_of% @OMA.S_mo_365831_c2.main := by
  intro β a hb pow gap d N p recEq j hj
  apply roots
  intro B
  let m := B + N + d
  have hm : B + N + d < 2^m := Nat.lt_two_pow_self
  let n := 2^(m+1) - j
  have hd : 2^(m+1) = 2^m * 2 := Nat.pow_succ 2 m
  have hn : n + j = 2^(m+1) := by unfold n; omega
  refine ⟨n, by omega, ?_⟩
  have hr := recEq n (by omega)
  rw [Finset.sum_eq_single j] at hr
  · rw [hn, pow] at hr
    exact (mul_eq_zero.mp hr).resolve_right (inv_ne_zero (sub_ne_zero.mpr (Ne.symm (hb _))))
  · intro i hi ne
    rw [Finset.mem_range] at hi
    have h : ∀ e : ℕ, n+i ≠ 2^e := by
      intro e
      by_cases hle : e ≤ m
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
      by_cases hge : m + 2 ≤ e
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        have hh : 2^(m+2) = 2^(m+1) * 2 := Nat.pow_succ 2 (m+1)
        omega
      have he : e = m+1 := by omega
      rw [he]
      omega
    rw [gap _ h, mul_zero]
  · exact fun h => (h (Finset.mem_range.mpr (by omega))).elim
