import OMAStatements.S_oeis_a077202_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a077202_c2

private theorem unique (x y p q : Nat) (hp : joined x y p) (hq : joined x y q) :
    p = q := by
  obtain ⟨k,hk,hl,hu,rfl⟩ := hp
  obtain ⟨m,hm,hl',hu',rfl⟩ := hq
  have he : k = m := by
    by_cases ha : k < m
    · have ht : 10^k ≤ (10:Nat)^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    by_cases hb : m < k
    · have ht : 10^m ≤ (10:Nat)^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  rw [he]

private theorem grows (u e : Nat → Nat) (h : run u e) (i j : Nat)
    (hij : i < j) (he : u i = u j) : u (i+1) < u (j+1) := by
  obtain ⟨hi,_,_,hm⟩ := h.2 i
  obtain ⟨hj,hp,hf,_⟩ := h.2 j
  rw [← he] at hj
  have hle := hm _ _ hj hp (fun a ha => hf a (by omega))
  have hne : u (i+1) ≠ u (j+1) := by
    intro hq
    rw [hq] at hi
    exact hf i hij (unique _ _ _ _ hi hj)
  omega

private theorem unbounded (u e : Nat → Nat) (h : run u e) (x : Nat) (hx : recurs u x) :
    ∀ b, ∃ n, b < n ∧ u n = x ∧ b < u (n+1) := by
  intro b
  induction b with
  | zero =>
    obtain ⟨i,hi,hu⟩ := hx 0
    obtain ⟨j,hj,hv⟩ := hx i
    have := grows u e h i j hj (hu.trans hv.symm)
    exact ⟨j,by omega,hv,by omega⟩
  | succ b ih =>
    obtain ⟨i,hi,hu,hs⟩ := ih
    obtain ⟨j,hj,hv⟩ := hx i
    have := grows u e h i j hj (hu.trans hv.symm)
    exact ⟨j,by omega,hv,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a077202_c2.main := by
  intro u e h
  refine ⟨grows u e h,?_⟩
  intro x _ _ _ hx
  have hb := unbounded u e h x hx
  refine ⟨hb,?_⟩
  intro y p hj hp
  obtain ⟨n,_,hn,hs⟩ := hb y
  apply Classical.byContradiction
  intro hnone
  rw [← hn] at hj
  have := (h.2 n).2.2.2 y p hj hp (fun i _ he => hnone ⟨i,he⟩)
  omega
