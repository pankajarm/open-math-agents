import OMAStatements.S_mo_336630_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_mo_336630_c2

theorem OMA.solution : type_of% @OMA.S_mo_336630_c2.main := by
  constructor
  · constructor
    · intro h
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        simp [ha 1 (Or.inr rfl), hb 1 (by decide)]
      · intro h1
        refine ⟨h.filter (fun n => 0 ≤ n), -(h.filter (fun n => n < 0)), ?_, ?_, ?_⟩
        · intro n hn
          rcases hn with hn|rfl
          · simp [Finsupp.filter_apply,not_le.mpr hn]
          · simp [Finsupp.filter_apply,h1]
        · intro n hn
          simp [Finsupp.filter_apply,not_lt.mpr hn.le]
        · apply Finsupp.ext
          intro n
          rcases lt_or_ge n 0 with hn|hn
          · simp [Finsupp.filter_apply,hn,not_le.mpr hn]
          · simp [Finsupp.filter_apply,hn,not_lt.mpr hn]
    · intro c
      exact ⟨Finsupp.single 1 c, Finsupp.single_eq_same⟩
  · intro I J inst P e h0 w hw h
    obtain ⟨a,ha⟩ := h
    have zero : ∀ j n, w j n = 0 := by
      intro j n
      rcases lt_or_ge n 0 with h|h
      · exact (hw j).1 n h
      · exact (hw j).2 n (by omega)
    intro i n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact mul_comm _ _
      | succ n =>
        have hw : wr P e i n = 0 := by simp [ha,zero]
        unfold wr at hw
        rw [Finset.sum_eq_single 0] at hw
        · simp only [Nat.sub_zero] at hw
          have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hn)
        · intro k hk hk0
          have hk' := Finset.mem_range.mp hk
          have A := ih k hk'
          have B := ih (n+1-k) (by omega)
          have heq : P e k * P i (n+1-k) = P i k * P e (n+1-k) := by
            apply mul_left_cancel₀ h0
            calc
              _ = P e k * (P e 0 * P i (n+1-k)) := by ring
              _ = P e k * (P i 0 * P e (n+1-k)) := by rw [B]
              _ = (P i 0 * P e k) * P e (n+1-k) := by ring
              _ = _ := by rw [← A]; ring
          rw [heq, sub_self, mul_zero]
        · simp
