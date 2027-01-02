import OMAStatements.S_mo_332134_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_332134_c2

theorem OMA.solution : type_of% @OMA.S_mo_332134_c2.main := by
  intro K X Y M N T Z _ _ _ _ _ source target push dx dy f hx hy hc hgen hlift
  have hsum : ∀ L : List (K × Z), ∃ L' : List (K × T),
      L'.length = L.length ∧ push (cycleSum source L') = cycleSum target L := by
    intro L
    induction L with
    | nil =>
      refine ⟨[], rfl, ?_⟩
      simp [cycleSum]
    | cons p L ih =>
      obtain ⟨a,z⟩ := p
      obtain ⟨t,d,hd,ht⟩ := hlift z
      obtain ⟨L', hlen, he⟩ := ih
      refine ⟨(a/d,t) :: L', by simp [hlen], ?_⟩
      rw [cycleSum, cycleSum, map_add, he, map_smul, ht, smul_smul,
        div_mul_cancel₀ _ hd]
  refine ⟨hsum, ?_⟩
  intro y
  obtain ⟨L,hL⟩ := hgen y
  obtain ⟨L', _, he⟩ := hsum L
  obtain ⟨x, hx'⟩ := hx (cycleSum source L')
  refine ⟨x, hy ?_⟩
  rw [hc, hx', he, hL]
