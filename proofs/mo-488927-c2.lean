import OMAStatements.S_mo_488927_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_488927_c2

private theorem squeezeGap (g : ℕ → ℝ) (h : collars g)
    (t : ℝ) (ht : 0 < t) (N : ℕ) : ∃ n ≥ N, g n < t := by
  obtain ⟨C,B,hC,h⟩ := h
  obtain ⟨M,hM⟩ := exists_nat_gt (C*B/t^2)
  let n := M + N
  have hn : C*B < (n:ℝ)*t^2 := by
    apply (div_lt_iff₀ (pow_pos ht 2)).mp
    exact hM.trans_le (Nat.cast_le.mpr (Nat.le_add_right M N))
  obtain ⟨L,A,ha,hL⟩ := h n
  refine ⟨n,Nat.le_add_left _ _,?_⟩
  by_contra! hv
  apply hn.not_ge
  calc
    (n:ℝ)*t^2 = ∑ _k ∈ Finset.range n, t^2 := by simp
    _ ≤ ∑ k ∈ Finset.range n, C*A k := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨h₁,h₂⟩ := hL k (Finset.mem_range.mp hk)
      exact (pow_le_pow_left₀ ht.le (hv.trans h₁) 2).trans h₂
    _ ≤ C*B := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ha hC.le

theorem OMA.solution : type_of% @OMA.S_mo_488927_c2.main := by
  intro I E o connected p d q D _ geom _ root sep ratio small apart conv
  have hp : ∀ i, 0 < (q i).r := by
    apply connected (fun i => 0 < (q i).r)
    · obtain ⟨n,h⟩ := conv o o (1/2) (by norm_num)
      linarith [(h n le_rfl).1.2,root n]
    intro i j hi e
    obtain ⟨c,hc,hr⟩ := ratio i j e
    let ε := min ((q i).r/2) (c*(q i).r/2)
    have hε : 0 < ε := lt_min (by linarith) (half_pos (mul_pos hc hi))
    obtain ⟨n,h⟩ := conv i j ε hε
    have l : (q i).r/2 < (p n i).r := by
      linarith [(h n le_rfl).1.1,show ε ≤ (q i).r/2 from min_le_left _ _]
    linarith [mul_lt_mul_of_pos_left l hc,hr n,(h n le_rfl).2.1.2,
      show ε ≤ c*(q i).r/2 from min_le_right _ _]
  refine ⟨hp,?_⟩
  intro i j hij
  have le : (q i).r + (q j).r ≤ D i j := by
    by_contra! h
    obtain ⟨n,hn⟩ := conv i j (((q i).r + (q j).r - D i j)/4) (by linarith)
    obtain ⟨a,b,c⟩ := hn n le_rfl
    linarith [a.1,b.1,c.2,sep n i j hij]
  refine ⟨le,?_⟩
  rw [← (geom i j).2,sq_eq_sq₀ (geom i j).1 (add_pos (hp i) (hp j)).le]
  constructor
  · intro e
    apply le.antisymm'
    by_contra! h
    let t := (D i j - (q i).r - (q j).r)/4
    have h₀ : 0 < t := by unfold t; linarith
    obtain ⟨N,hN⟩ := conv i j t h₀
    obtain ⟨n,hn,hg⟩ := squeezeGap _ (small i j e) t h₀ N
    obtain ⟨a,b,c⟩ := hN n hn
    linarith [a.2,b.2,c.1,show 4*t = D i j - (q i).r - (q j).r by unfold t; ring]
  intro h
  by_contra e
  obtain ⟨t,ht,ha⟩ := apart i j hij e
  obtain ⟨n,hn⟩ := conv i j (t/4) (by linarith)
  obtain ⟨a,b,c⟩ := hn n le_rfl
  linarith [a.1,b.1,c.2,ha n]
