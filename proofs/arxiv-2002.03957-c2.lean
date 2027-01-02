import OMAStatements.S_arxiv_2002_03957_c2
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic

open OMA.S_arxiv_2002_03957_c2

open Finset

private theorem oddAux {H : Type} [AddCommGroup H] (k n : ℕ) (x : H)
    (h : (2*k+1) • x = 0) (q : (2^n : ℕ) • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using q
  | succ n ih =>
    have h2 : (2 : ℕ) • x = 0 := by
      apply ih
      · rw [← mul_smul, Nat.mul_comm, mul_smul, h, smul_zero]
      · rw [← mul_smul, ← pow_succ]
        exact q
    rw [add_smul, one_smul, Nat.mul_comm, mul_smul, h2, smul_zero, zero_add] at h
    exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03957_c2.main := by
  intro H _ m F P _ A e π h0 hm _ hp hπ
  have step : ∀ i < m, ∀ x ∈ F i, (2^e i : ℕ) • x ∈ F (i+1) := by
    intro i hi x hx
    obtain ⟨y,hy⟩ := hπ i hi x hx
    have h : (2^e i : ℕ) • y = 0 := Subtype.ext (hp i hi y.val)
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (F (i+1)) ((2^e i : ℕ) • x) = 0
    rw [map_nsmul]
    change (2^e i : ℕ) • QuotientAddGroup.mk x = (0 : H ⧸ F (i+1))
    rw [← hy, ← map_nsmul, h, map_zero]
  have ann : ∀ x : H, (2^(∑ i ∈ range m, e i) : ℕ) • x = 0 := by
    intro x
    have ind : ∀ j ≤ m, (2^(∑ i ∈ range j, e i) : ℕ) • x ∈ F j := by
      intro j hj
      induction j with
      | zero => simp [h0]
      | succ j ih =>
        rw [sum_range_succ, pow_add, Nat.mul_comm, mul_smul]
        exact step j hj _ (ih (by omega))
    have h := ind m le_rfl
    simpa only [hm, AddSubgroup.mem_bot] using h
  exact ⟨ann, fun x k h => oddAux k _ x h (ann x)⟩
