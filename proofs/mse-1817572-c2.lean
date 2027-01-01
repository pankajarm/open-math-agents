import OMAStatements.S_mse_1817572_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Logic.ExistsUnique

open OMA.S_mse_1817572_c2

private theorem classify {A : Type} [AddCommGroup A] [Module ℂ A]
    (W : Submodule ℂ (Four A)) (h : stable W) : ∃! S, block W S := by
  let S : Submodule ℂ A := {
    carrier := {a | (a,0,0,0) ∈ W}
    zero_mem' := W.zero_mem
    add_mem' := by
      intro x y hx hy
      change (x,0,0,0) ∈ W at hx
      change (y,0,0,0) ∈ W at hy
      change (x+y,0,0,0) ∈ W
      simpa using W.add_mem hx hy
    smul_mem' := by
      intro k x hx
      change (x,0,0,0) ∈ W at hx
      change (k • x,0,0,0) ∈ W
      simpa using W.smul_mem k hx }
  have left (a : A) (ha : (0,a,0,0) ∈ W) : a ∈ S := by
    change (a,0,0,0) ∈ W
    simpa using (h _ _ _ _ ha).2.2.2.2.1
  have right (a : A) (ha : a ∈ S) : (0,a,0,0) ∈ W := by
    simpa using (h a 0 0 0 ha).2.2.2.2.2
  refine ⟨S,?_,?_⟩
  · intro a b c d
    constructor
    · intro hw
      obtain ⟨hc,ha,hd,hb,_,_⟩ := h a b c d hw
      exact ⟨(h _ _ _ _ ha).1,left b (h _ _ _ _ hb).2.2.1,hc,left d hd⟩
    · rintro ⟨ha,hb,hc,hd⟩
      have ka : (a,0,0,0) ∈ W := ha
      have kb := right b hb
      have kc := (h c 0 0 0 hc).2.1
      have kd := (h _ _ _ _ (right d hd)).2.2.2.1
      simpa using W.add_mem (W.add_mem ka kb) (W.add_mem kc kd)
  · intro T ht
    unfold block at ht
    apply Submodule.ext
    intro a
    change a ∈ T ↔ (a,0,0,0) ∈ W
    simp [ht,T.zero_mem]

theorem OMA.solution : type_of% @OMA.S_mse_1817572_c2.main := by
  constructor
  · intro A _ _ W
    refine ⟨classify W,?_⟩
    rintro ⟨S,hs,_⟩ a b c d hw
    unfold block at hs
    obtain ⟨ha,hb,hc,hd⟩ := (hs _ _ _ _).1 hw
    simp [hs,ha,hb,hc,hd,S.zero_mem,S.neg_mem hc,S.neg_mem hd]
  · intro W hw
    obtain ⟨S,hs,_⟩ := classify W hw
    unfold block at hs
    by_cases h : ∃ a : ℂ, a ∈ S ∧ a ≠ 0
    · right
      obtain ⟨a,ha,hn⟩ := h
      have allMem (b : ℂ) : b ∈ S := by
        simpa [smul_eq_mul,hn] using S.smul_mem (b/a) ha
      apply Submodule.ext
      rintro ⟨a,b,c,d⟩
      simp [hs,allMem]
    · left
      have onlyZero (a : ℂ) (ha : a ∈ S) : a = 0 := by
        by_contra hn
        exact h ⟨a,ha,hn⟩
      apply le_antisymm _ bot_le
      rintro ⟨a,b,c,d⟩ hx
      obtain ⟨ha,hb,hc,hd⟩ := (hs _ _ _ _).1 hx
      rw [onlyZero a ha,onlyZero b hb,onlyZero c hc,onlyZero d hd]
      exact Submodule.zero_mem _
