import OMAStatements.S_mo_339396_c2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open OMA.S_mo_339396_c2 CStarModule

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_339396_c2.main := by
  intro A E _ _ _ _ _ _ _ _ _ T dom sym pos ran S
  have hin : T ≤ S := T.le_topologicalClosure
  have hclosed : IsClosed (S : Set (E × E)) := T.isClosed_topologicalClosure
  have ic : Continuous (fun p : E × E => inner A p.1 p.2) :=
    CStarModule.continuous_inner
  have sy (p : E × E) (hp : p ∈ S) (q : E × E) (hq : q ∈ S) :
      inner A p.2 q.1 = inner A p.1 q.2 := by
    have aux (r : E × E) (hr : r ∈ T) : inner A p.2 r.1 = inner A p.1 r.2 := by
      have h : (T : Set (E × E)) ⊆ {z | inner A z.2 r.1 = inner A z.1 r.2} :=
        fun z hz => sym z hz r hr
      exact closure_minimal h (isClosed_eq (ic.comp (continuous_snd.prodMk continuous_const))
        (ic.comp (continuous_fst.prodMk continuous_const))) hp
    have h : (T : Set (E × E)) ⊆ {z | inner A p.2 z.1 = inner A p.1 z.2} :=
      fun z hz => aux z hz
    exact closure_minimal h (isClosed_eq (ic.comp (continuous_const.prodMk continuous_fst))
      (ic.comp (continuous_const.prodMk continuous_snd))) hq
  have po : ∀ p ∈ S, 0 ≤ inner A p.1 p.2 := by
    have h : (T : Set (E × E)) ⊆ {z | 0 ≤ inner A z.1 z.2} := fun z hz => pos z hz
    exact fun _ hp => closure_minimal h (isClosed_le continuous_const ic) hp
  have uniq (x y z : E) (hy : (x,y) ∈ S) (hz : (x,z) ∈ S) : y = z := by
    have h : {u : E | ∃ v, (u,v) ∈ T} ⊆ {u | inner A u y = inner A u z} := by
      rintro u ⟨v,hv⟩
      exact (sy _ (hin hv) _ hy).symm.trans (sy _ (hin hv) _ hz)
    have hc : inner A (y-z) y = inner A (y-z) z :=
      closure_minimal h (isClosed_eq (ic.comp (continuous_id.prodMk continuous_const))
        (ic.comp (continuous_id.prodMk continuous_const))) (dom (y-z))
    apply sub_eq_zero.mp
    exact (CStarModule.inner_self (A := A)).mp (by rw [CStarModule.inner_sub_right,hc,sub_self])
  have estimate (p : E × E) (hp : p ∈ S) : ‖p‖ ≤ ‖p.1+p.2‖ := by
    have h₁ : 0 ≤ inner A p.1 p.1 := CStarModule.inner_self_nonneg
    have h₂ : 0 ≤ inner A p.2 p.2 := CStarModule.inner_self_nonneg
    have h₃ := po p hp
    have h₄ : 0 ≤ inner A p.2 p.1 := (sy p hp p hp).symm ▸ h₃
    rw [Prod.norm_def]
    apply max_le
    all_goals
      rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A),
        CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (p.1+p.2)]
      apply Real.sqrt_le_sqrt
      apply CStarAlgebra.norm_le_norm_of_nonneg_of_le CStarModule.inner_self_nonneg
      rw [CStarModule.inner_add_left,CStarModule.inner_add_right,CStarModule.inner_add_right]
    · exact (le_add_of_nonneg_right h₃).trans (le_add_of_nonneg_right (add_nonneg h₄ h₂))
    · exact (le_add_of_nonneg_left h₄).trans (le_add_of_nonneg_left (add_nonneg h₁ h₃))
  have onto : ∀ z : E, ∃ p ∈ S, p.1 + p.2 = z := by
    let f : S → E := fun p => p.val.1 + p.val.2
    have hf : AntilipschitzWith 1 f := by
      apply AntilipschitzWith.of_le_mul_dist
      intro p q
      rw [NNReal.coe_one,one_mul,Subtype.dist_eq,dist_eq_norm,dist_eq_norm]
      apply (estimate (p.val-q.val) (S.sub_mem p.property q.property)).trans
      change ‖p.val.1-q.val.1+(p.val.2-q.val.2)‖ ≤ ‖p.val.1+p.val.2-(q.val.1+q.val.2)‖
      rw [add_sub_add_comm]
    have hu : UniformContinuous f := (uniformContinuous_fst.comp uniformContinuous_subtype_val).add
      (uniformContinuous_snd.comp uniformContinuous_subtype_val)
    let : CompleteSpace S := hclosed.completeSpace_coe
    have h : {z | ∃ p ∈ T, p.1 + p.2 = z} ⊆ Set.range f := by
      rintro z ⟨p,hp,rfl⟩
      exact ⟨⟨p,hin hp⟩,rfl⟩
    intro z
    obtain ⟨p,hp⟩ := closure_minimal h (hf.isClosed_range hu) (ran z)
    exact ⟨p.val,p.property,hp⟩
  refine ⟨hin,hclosed,uniq,po,?_,onto⟩
  intro x y
  refine ⟨fun h q hq => sy q hq _ h,fun adj => ?_⟩
  obtain ⟨⟨a,b⟩,hs,e⟩ := onto (x+y)
  change a+b=x+y at e
  have ey : y-b = a-x := by rw [sub_eq_sub_iff_add_eq_add,add_comm y,e]
  obtain ⟨q,hq,eq⟩ := onto (x-a)
  have zero : inner A (x-a) (x-a) = 0 := by
    conv_lhs => lhs; rw [← eq]
    rw [CStarModule.inner_add_left,CStarModule.inner_sub_right (x := q.2),adj q hq,
      show inner A q.2 a = inner A q.1 b from sy q hq _ hs,
      ← CStarModule.inner_sub_right,ey,← CStarModule.inner_add_right]
    simp
  have xa : x = a := sub_eq_zero.mp ((CStarModule.inner_self (A := A)).mp zero)
  subst x
  have by' := add_left_cancel e
  rwa [← by']
