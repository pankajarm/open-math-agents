import OMAStatements.S_mo_404621_c2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_404621_c2.main := by
  classical
  intro K G P A ι _ _ _ _ _ _ _ _ _ φ res U c hU hc h0 lift
  let W := {x : A | x ∈ U ∧ ∀ i, ‖c i x‖ ≤ 1}
  have hw : W ∈ 𝓝 (0:A) := by
    refine inter_mem hU (eventually_all.mpr ?_)
    intro i
    have small := ((hc i).sub (continuousAt_const (y := c i 0))).norm.eventually
      (gt_mem_nhds (show ‖c i 0 - c i 0‖ < (1:ℝ) by simp))
    filter_upwards [small] with x hx
    have hh : ‖c i x - c i 0‖ < 1 := hx
    simpa using (IsUltrametricDist.norm_add_le_max (c i x - c i 0) (c i 0)).trans
      (max_le hh.le (h0 i))
  have nb (x : A) : ∃ V : Set A, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, ∀ z ∈ V, y-z ∈ W := by
    have h : (fun t : A × A => t.1 - t.2) ⁻¹' W ∈ 𝓝 (x,x) :=
      (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds (by simpa using hw)
    obtain ⟨s,t,hs,hx,ht,hy,sub⟩ := mem_nhds_prod_iff'.mp h
    exact ⟨s ∩ t,hs.inter ht,⟨hx,hy⟩,fun y h₁ z h₂ => sub (show (y,z) ∈ s ×ˢ t from ⟨h₁.1,h₂.2⟩)⟩
  choose V ho hx diff using nb
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  refine ⟨s.card.factorial,Nat.factorial_pos _,?_⟩
  intro x
  have cover (i : Fin (s.card+1)) : ∃ j : ↥s, φ (i.val • x) ∈ V j.val := by
    obtain ⟨j,hj,hm⟩ := mem_iUnion₂.mp (hs (mem_univ (φ (i.val • x))))
    exact ⟨⟨j,hj⟩,hm⟩
  choose tag ht using cover
  obtain ⟨i,j,ne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by simp)
  have step (a b : Fin (s.card+1)) (lt : a < b) (e : tag a = tag b) :
      ∃ y : P, res y = s.card.factorial • x := by
    have hh := ht a
    rw [e] at hh
    have hw' := diff _ _ (ht b) _ hh
    have hz : φ ((b.val-a.val) • x) ∈ W := by rw [sub_nsmul _ lt.le,← sub_eq_add_neg,map_sub]; exact hw'
    obtain ⟨y,hy⟩ := lift _ hz.1 hz.2
    obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt (show a.val < b.val from lt))
      (show b.val - a.val ≤ s.card by omega)
    exact ⟨m • y,by rw [map_nsmul,hy,← mul_smul,hm,mul_comm]⟩
  exact (lt_or_gt_of_ne ne).elim (fun h => step _ _ h he) (fun h => step _ _ h he.symm)
