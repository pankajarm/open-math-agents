import OMAStatements.S_arxiv_2203_13730_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2203_13730_c2

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13730_c2.main := by
  intro F _ _ h x y z
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨p,q,a,b,⟨_,lev⟩,rfl,rfl,rfl⟩
      linear_combination p*b*lev
    · intro rel
      by_cases hx : x = 0
      · subst x
        by_cases hz : z-h = 0
        · have e : z = h := sub_eq_zero.mp hz
          subst z
          exact ⟨0,1,2*h,y,by simp [above,stable]⟩
        · rw [zero_mul, eq_comm, mul_eq_zero] at rel
          have e := rel.resolve_left hz
          refine ⟨z-h,y,0,1,⟨Or.inl hz, ?_⟩, by ring, by ring, by ring⟩
          linear_combination -e
      · refine ⟨1,(z+h)/x,x,z-h,⟨Or.inl one_ne_zero, ?_⟩, by ring, ?_, by ring⟩
        · rw [div_mul_cancel₀ _ hx]
          ring
        · field_simp
          linear_combination -rel
  · intro p q a b
    constructor
    · rintro ⟨⟨nz,e⟩,x0,y0,z0⟩
      refine ⟨nz,?_⟩
      rw [add_zero] at z0
      rcases nz with hp|hq
      · exact ⟨(mul_eq_zero.mp x0).resolve_left hp, (mul_eq_zero.mp z0).resolve_left hp⟩
      · have t : q*a = 0 := by linear_combination e+z0
        exact ⟨(mul_eq_zero.mp t).resolve_left hq, (mul_eq_zero.mp y0).resolve_left hq⟩
    · rintro ⟨nz,rfl,rfl⟩
      simp [above,stable,nz]
  · rintro p q a b r s c d ⟨⟨nz,e⟩,px,qy,pz⟩ ⟨⟨nz',e'⟩,rx,sy,rz⟩
    have t : q*a = s*c := by linear_combination e-e'+pz-rz
    have u : p*b = r*d := by linear_combination pz-rz
    have same : orbit p q a b r s c d ↔ p*s = q*r := by
      constructor
      · rintro ⟨w,_,rfl,rfl,_,_⟩
        ring
      · intro col
        obtain ⟨w,wr,ws⟩ : ∃ w, r = w*p ∧ s = w*q := by
          rcases nz with hp|hq
          · refine ⟨r/p,(div_mul_cancel₀ _ hp).symm,?_⟩
            field_simp
            linear_combination col
          · refine ⟨s/q,?_,(div_mul_cancel₀ _ hq).symm⟩
            field_simp
            linear_combination -col
        have wn : w ≠ 0 := by
          rintro rfl
          simp [wr,ws] at nz'
        refine ⟨w,wn,wr,ws,?_⟩
        subst r s
        rcases nz with hp|hq
        · constructor
          · apply mul_left_cancel₀ hp
            linear_combination px-rx
          · apply mul_left_cancel₀ hp
            linear_combination u
        · constructor
          · apply mul_left_cancel₀ hq
            linear_combination t
          · apply mul_left_cancel₀ hq
            linear_combination qy-sy
    refine ⟨same, ?_⟩
    intro away
    apply same.mpr
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst a b
        have eh : h = 0 := by linear_combination -e/2
        simp [eh] at px qy pz
        simp [eh, ← px, ← qy, ← pz] at away
      · apply mul_right_cancel₀ hb
        linear_combination s*u-r*(qy-sy)
    · apply mul_right_cancel₀ ha
      linear_combination s*(px-rx)-r*t
