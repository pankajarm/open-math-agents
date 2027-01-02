import OMAStatements.S_arxiv_2502_18575_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_2502_18575_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575_c2.main := by
  intro n hn N χ C h0 add per cos ord
  let x := ((n:ℤ)+1)*n
  let y := fun i : ℕ => ((n:ℤ)+1)*(i+1)
  have hx : χ x = χ (-(n:ℤ)) := by
    rw [← per (-(n:ℤ))]
    congr 1
    dsimp [x,N]
    ring
  have hx' : χ (-x) = χ (n:ℤ) := by
    rw [← per (-x)]
    congr 1
    dsimp [x,N]
    ring
  have calcF (j : ℤ) : factor χ x j = ((C n-C j : ℝ) : ℂ) := by
    have h : χ (-x)*χ x = 1 := by rw [← add,neg_add_cancel,h0]
    have g : χ (-j)*χ j = 1 := by rw [← add,neg_add_cancel,h0]
    have t : χ x + χ (-x) = (C n : ℂ) := by rw [hx,hx',add_comm,cos]
    unfold factor
    rw [sub_eq_add_neg x j, add x j, add x (-j), Complex.ofReal_sub, ← t, ← cos]
    linear_combination (χ x * χ j * χ (-j) - χ j - χ (-j))*h + χ x*g
  let p := fun k : ℕ => ∏ i ∈ range k, (C n-C (y i))
  have eq (k : ℕ) : term χ n k = (p k : ℂ) := by
    unfold term p
    change _ = Complex.ofRealHom _
    rw [map_prod]
    apply prod_congr rfl
    intro i _
    exact calcF (y i)
  have pos : ∀ k < n, 0 < p k := by
    intro k hk
    apply prod_pos
    intro i hi
    rw [mem_range] at hi
    apply sub_pos.mpr
    apply ord
    · omega
    · dsimp [y]
      nlinarith [show (0:ℤ) ≤ i by omega, show (0:ℤ) ≤ n by omega]
    · dsimp [y,N]
      have ht : (i:ℤ)+1 ≤ n-1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (n:ℤ)+1 by omega)]
  refine ⟨fun k hk => ⟨p k,pos k hk,eq k⟩, ∑ k ∈ range n, p k, ?_, ?_⟩
  · have e : p 0 = 1 := by simp [p]
    have hs : 0 < ∑ k ∈ (range n).erase 0, p k := by
      apply sum_pos
      · intro k hk
        exact pos _ (mem_range.mp (mem_of_mem_erase hk))
      · exact ⟨1, mem_erase.mpr ⟨by decide, mem_range.mpr hn⟩⟩
    rw [← sum_erase_add (range n) p (mem_range.mpr (by omega : 0 < n)),e]
    linarith
  · change _ = Complex.ofRealHom _
    rw [map_sum]
    exact sum_congr rfl (fun k _ => eq k)
