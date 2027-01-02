import OMAStatements.S_mo_336630_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_336630_c2

theorem OMA.solution : type_of% @OMA.S_mo_336630_c2.main := by
  have crit (m : ℕ) (h : Laurent) : cuspBoundary m h ↔
      ∀ n : ℤ, 0 < n → n ≤ m → h n = 0 := by
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩ n hn hm
      simp [ha n (Or.inr ⟨hn,hm⟩), hb n hn]
    · intro h1
      refine ⟨h.filter (fun n => 0 ≤ n), -(h.filter (fun n => n < 0)), ?_, ?_, ?_⟩
      · intro n hn
        rcases hn with hn|⟨hn,hm⟩
        · simp [Finsupp.filter_apply,not_le.mpr hn]
        · simp [Finsupp.filter_apply,h1 n hn hm]
      · intro n hn
        simp [Finsupp.filter_apply,not_lt.mpr hn.le]
      · apply Finsupp.ext
        intro n
        rcases lt_or_ge n 0 with hn|hn
        · simp [Finsupp.filter_apply,hn,not_le.mpr hn]
        · simp [Finsupp.filter_apply,hn,not_lt.mpr hn]
  have van (w) (hw : twoCharts w) : w = 0 := by
    apply Finsupp.ext
    intro n
    rcases lt_or_ge n 0 with h|h
    · exact hw.1 n h
    · exact hw.2 n (by omega)
  refine ⟨crit,?_,?_,van,?_⟩
  · intro m h
    refine ⟨h.filter (fun n => 0 < n ∧ n ≤ m),⟨?_,?_⟩,?_⟩
    · intro n hn
      have h' : ¬(0 < n ∧ n ≤ m) := by omega
      simp [Finsupp.filter_apply,h']
    · apply (crit _ _).mpr
      intro n hn hm
      simp [Finsupp.filter_apply,hn,hm]
    · rintro r ⟨hr,hd⟩
      apply Finsupp.ext
      intro n
      by_cases e : 0 < n ∧ n ≤ m
      · have hl := (crit _ _).mp hd n e.1 e.2
        simp only [Finsupp.sub_apply,sub_eq_zero] at hl
        simpa [Finsupp.filter_apply,e] using hl.symm
      · simp [Finsupp.filter_apply,e,hr n (by omega)]
  · intro m n hn hm h
    have := (crit _ _).mp h n hn hm
    simpa using this
  intro I J inst P e h0 w hw h
  obtain ⟨a,ha⟩ := h
  have zero (j) : w j = 0 := van (w j) (hw j)
  have hw0 (i n) : wr P e i n = 0 := by simp [ha,zero]
  have coeff : ∀ i n, P e 0 * P i n = P i 0 * P e n := by
    intro i n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact mul_comm _ _
      | succ n =>
        have hw := hw0 i n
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

  refine ⟨hw0,coeff,?_⟩
  intro N u v i
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [← mul_assoc,coeff i n]
