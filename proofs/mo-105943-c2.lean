import OMAStatements.S_mo_105943_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

open OMA.S_mo_105943_c2

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_105943_c2.main := by
  intro A r D
  classical
  have inc (x : A) (s t : ℝ) :
      D.L (D.α (s+t) x - D.α s x) = D.L (D.α t x - x) := by
    rw [D.law,← map_sub,D.invL]
  refine ⟨⟨le_rfl,?_⟩,?_⟩
  · intros
    simp [D.zero]
  intro x B
  refine ⟨?_,?_,?_⟩
  · rintro ⟨bp,v⟩
    refine ⟨by positivity,?_⟩
    intro h h0 h1
    rcases h0.eq_or_lt with h0|hp
    · subst h
      simp [D.init,D.zero]
    have hu : ∃ k : ℕ, 1 < (k:ℝ)*h := by
      obtain ⟨k,hk⟩ := exists_nat_gt (1/h)
      exact ⟨k,(div_lt_iff₀ hp).mp hk⟩
    obtain ⟨n,hn,hn'⟩ : ∃ n : ℕ, (n:ℝ)*h ≤ 1 ∧ 1 < (n+1:ℝ)*h := by
      have up := Nat.find_spec hu
      cases e : Nat.find hu with
      | zero => rw [e] at up; norm_num at up
      | succ n =>
        refine ⟨n,le_of_not_gt (Nat.find_min hu (show n < Nat.find hu by omega)),?_⟩
        rw [e,Nat.cast_succ] at up
        exact up
    have hn1 : 1 ≤ (n:ℝ) := by
      have hnat : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by
        intro z
        subst n
        simp only [Nat.cast_zero,zero_add,one_mul] at hn'
        exact h1.not_gt hn')
      exact_mod_cast hnat
    let p := fun k : ℕ => (k:ℝ)*h
    have mon : Monotone p := fun i j hij =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) h0
    have part := v p n mon (by simp [p]) hn
    have e (i : ℕ) : D.L (D.α (p (i+1)) x - D.α (p i) x) = D.L (D.α h x - x) := by
      rw [show p (i+1) = p i + h by simp [p,add_mul], inc]
    simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at part
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith)
    have hh : 1 ≤ 2 * (n:ℝ) * h := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh bp]
  · rintro ⟨bp,u⟩
    refine ⟨bp,?_⟩
    intro p n mon h0 h1
    calc
      _ ≤ ∑ i ∈ Finset.range n, B*(p (i+1)-p i) := by
        apply Finset.sum_le_sum
        intro i hi
        have up := mon (show i+1 ≤ n from Finset.mem_range.mp hi)
        have dn := mon (Nat.zero_le i)
        have pp := mon (Nat.le_succ i)
        have e := inc x (p i) (p (i+1)-p i)
        rw [show p i + (p (i+1)-p i) = p (i+1) by ring] at e
        rw [e]
        exact u _ (sub_nonneg.mpr pp) (by linarith)
      _ = B * (p n - p 0) := by
        rw [← Finset.mul_sum]
        congr 1
        clear h0 h1
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,ih];ring
      _ ≤ B := by nlinarith [mul_le_mul_of_nonneg_left (show p n - p 0 ≤ 1 by linarith) bp]
  rintro ⟨bp,v⟩
  refine ⟨⟨bp,?_⟩,?_,?_⟩
  · intro p n m a b
    apply le_trans _ (v p n m a b)
    apply Finset.sum_le_sum
    intro i _
    rw [map_neg,map_neg,neg_sub_neg, ←neg_sub, D.negL]
  · rintro y C ⟨cp,w⟩
    refine ⟨⟨add_nonneg bp cp,?_⟩,
      ⟨add_nonneg (mul_nonneg (D.pos x) cp) (mul_nonneg bp (D.pos y)),?_⟩⟩
    · intro p n m a b
      apply le_trans _ (add_le_add (v p n m a b) (w p n m a b))
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [map_add,map_add,add_sub_add_comm]
      exact D.tr _ _
    · intro p n m a b
      apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (w p n m a b) (D.pos x))
        (mul_le_mul_of_nonneg_right (v p n m a b) (D.pos y)))
      rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul,map_mul]
      have id (a b c d : A) : a*b-c*d = a*(b-d)+(a-c)*d := by noncomm_ring
      rw [id]
      apply (D.tr _ _).trans
      rw [←D.invN (p (i+1)) x,←D.invN (p i) y]
      exact add_le_add (D.left _ _) (D.right _ _)
  · intro y xy yx
    refine ⟨mul_nonneg (sq_nonneg _) bp,?_⟩
    intro p n m a b
    apply le_trans _ (mul_le_mul_of_nonneg_left (v p n m a b) (sq_nonneg (D.N y)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have eq (s t : ℝ) : D.α s y - D.α t y =
        -(D.α s y * (D.α s x - D.α t x) * D.α t y) := by
      rw [mul_sub,sub_mul,← map_mul,yx,map_one,one_mul,
        mul_assoc,← map_mul,xy,map_one,mul_one,neg_sub]
    rw [eq,D.negL]
    apply (D.right _ _).trans
    rw [D.invN]
    apply (mul_le_mul_of_nonneg_right (D.left _ _) (D.pos y)).trans
    rw [D.invN]
    exact le_of_eq (by ring)
