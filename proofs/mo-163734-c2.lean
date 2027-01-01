import OMAStatements.S_mo_163734_c2
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.LinearMap.End

open OMA.S_mo_163734_c2

theorem OMA.solution : type_of% @OMA.S_mo_163734_c2.main := by
  intro A _ _ s d e hs hd he anti dd
  let Z : Subalgebra ℚ A := {
    carrier := {x | e x = 0}
    algebraMap_mem' := by
      intro r
      change e (algebraMap ℚ A r) = 0
      rw [Algebra.algebraMap_eq_smul_one,map_smul,he.one,smul_zero]
    add_mem' := by
      intro a b ha hb
      exact (map_add e a b).trans (by rw [show e a = 0 from ha,show e b = 0 from hb,add_zero])
    mul_mem' := by
      intro a b ha hb
      exact (he.rule a b).trans (by rw [show e a = 0 from ha,show e b = 0 from hb,
        zero_mul,mul_zero,zero_add])
    zero_mem' := map_zero e
    one_mem' := he.one }
  have closed (z : Z) : e z.val = 0 := z.prop
  have parity (z : Z) : e (s z.val) = 0 := by rw [he.parity,closed,map_zero,neg_zero]
  let B : Ideal Z := {
    carrier := {z | ∃ y, e y = z.val}
    zero_mem' := ⟨0,map_zero e⟩
    add_mem' := by
      rintro z t ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,(map_add e x y).trans (by rw [hx,hy]; rfl)⟩
    smul_mem' := by
      rintro t z ⟨y,hy⟩
      exact ⟨s t.val * y,(he.rule _ _).trans (by rw [parity,zero_mul,zero_add,hs,hy]; rfl)⟩ }
  have hB : B.IsTwoSided := by
    constructor
    rintro z t ⟨y,hy⟩
    exact ⟨y*t.val,(he.rule _ _).trans (by rw [closed,mul_zero,add_zero,hy]; rfl)⟩
  let _ := hB
  let p := Ideal.Quotient.mkₐ ℚ B
  have zero (z : Z) : p z = 0 ↔ ∃ y, e y = z.val := Ideal.Quotient.eq_zero_iff_mem
  have dc (z : Z) : e (d z.val) = 0 := by rw [anti,closed,map_zero,neg_zero]
  have exactD (z : Z) : ∃ y, d (e y) = d z.val :=
    dd _ (hd.sq _) (dc z) (.inl ⟨_,rfl⟩)
  have ed (y : A) : e (-d y) = d (e y) := by rw [map_neg,anti,neg_neg]
  refine ⟨Z,B,hB,fun _ => Iff.rfl,fun _ => Iff.rfl,?_,?_,?_,?_,?_,?_⟩
  · intro z
    refine ⟨⟨s z.val,parity z⟩,rfl,?_⟩
    rintro ⟨y,hy⟩
    exact ⟨-s y,by rw [map_neg,he.parity,neg_neg,hy]⟩
  · intro z
    obtain ⟨y,hy⟩ := exactD z
    exact ⟨⟨d z.val,dc z⟩,rfl,(zero _).mpr ⟨-d y,(ed y).trans hy⟩⟩
  · intro x hx
    have eclosed : d (e x) = 0 := by rw [← ed,hx,neg_zero,map_zero]
    obtain ⟨y,hy⟩ := dd _ eclosed (he.sq _) (.inr ⟨x,rfl⟩)
    have hy' : e (x + d y) = 0 := by rw [map_add,anti,hy,add_neg_cancel]
    exact ⟨⟨x+d y,hy'⟩,by change d (x+d y) = 0; rw [map_add,hx,hd.sq,add_zero],y,rfl⟩
  · rintro z ⟨x,hx⟩
    have hz : d z.val = 0 := by rw [← hx,hd.sq]
    obtain ⟨y,hy⟩ := dd _ hz (closed z) (.inl ⟨x,hx⟩)
    exact ⟨⟨e y,he.sq y⟩,hy⟩
  · intro c
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℚ B c
    obtain ⟨y,hy⟩ := exactD z
    let b : Z := ⟨e y,he.sq y⟩
    have hb : p b = 0 := (zero b).mpr ⟨y,rfl⟩
    refine ⟨z-b,?_,?_⟩
    · change d (z.val-e y) = 0
      rw [map_sub,hy,sub_self]
    · change p (z-b) = p z
      rw [map_sub,hb,sub_zero]
  · intro z hz h
    obtain ⟨y,hy⟩ := dd _ hz (closed z) (.inr ((zero z).mp h))
    exact ⟨⟨e y,he.sq y⟩,hy⟩
