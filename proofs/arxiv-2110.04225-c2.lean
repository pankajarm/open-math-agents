import OMAStatements.S_arxiv_2110_04225_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2110_04225_c2

open Finset

private theorem transfer {s t b : ℕ → ℝ} (v : ℝ)
    (h : ∀ n, |s n-t n| ≤ b n) (hb : tends b 0) (ht : tends t v) :
    tends s v := by
  intro ε he
  obtain ⟨m,hm⟩ := hb (ε/2) (by linarith)
  obtain ⟨l,hl⟩ := ht (ε/2) (by linarith)
  refine ⟨m+l, ?_⟩
  intro n hn
  have h1 := (abs_lt.mp (hm n (by omega))).2
  obtain ⟨h2,h3⟩ := abs_lt.mp (hl n (by omega))
  obtain ⟨h4,h5⟩ := abs_le.mp (h n)
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_04225_c2.main := by
  intro I _ F w j L B V mono prod card peak slow
  let M : ℕ → ℝ := fun n => w n (j n)
  have near : ∀ n, |rate L (tv F w) n - rate L M n| ≤ rate L B n := by
    intro n
    obtain ⟨hb,hc⟩ := card n
    obtain ⟨hj,hp,hg,hn⟩ := peak n
    have lo : M n ≤ 2 * tv F w n := by
      have hh := sum_le_sum (s := (F n).erase (j n))
        (fun i _ => min_le_left (w n i) (0:ℝ))
      unfold tv M
      linarith [sum_erase_add (F n) (w n) hj]
    have hi : tv F w n ≤ B n * M n := by
      calc
        _ ≤ ∑ _i ∈ F n, M n := sum_le_sum hg
        _ = ((F n).card : ℝ)* M n := by rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hp.le
    have mp : 0 < M n := hp
    have tp : 0 < tv F w n := by linarith
    have bp : 0 < B n := by linarith
    have lo' : M n ≤ B n * tv F w n :=
      lo.trans (mul_le_mul_of_nonneg_right hb tp.le)
    have a := mono _ _ mp lo'
    have b := mono _ _ tp hi
    rw [prod _ _ bp tp] at a
    rw [prod _ _ bp mp] at b
    have den : 0 ≤ 2*(n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    unfold rate
    rw [abs_of_pos tp,abs_of_pos mp,abs_of_pos bp, ← sub_div]
    apply abs_le.mpr
    rw [← neg_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) den,
      div_le_div_of_nonneg_right (by linarith) den⟩
  exact ⟨transfer V (fun n => by rw [abs_sub_comm]; exact near n) slow,
    transfer V near slow⟩
