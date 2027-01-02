import OMAStatements.S_arxiv_2504_16771_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2504_16771_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16771_c2.main := by
  classical
  intro F _ P Q n S p0 pi p1 hom inf roots
  have slope (x y : F) (ne : x ≠ 0 ∨ y ≠ 0) (h : Q x y = 0) :
      ∃ z : ↥S, x = z.val*y := by
    have hy : y ≠ 0 := by
      intro e
      subst y
      exact ne.elim (fun hx => hx (inf x h)) (fun k => k rfl)
    have e := hom y⁻¹ x y
    rw [inv_mul_cancel₀ hy,h,mul_zero] at e
    exact ⟨⟨_,roots _ e⟩,by field_simp⟩
  constructor
  · rintro a b c d ⟨det,k,hk,matchK⟩
    have h0 : Q b d = 0 := by simpa [p0] using matchK 0 1
    have hd : d ≠ 0 := by
      intro e
      subst d
      exact det (by rw [inf b h0,mul_zero,zero_mul])
    refine ⟨hd,?_,d⁻¹^n*k,mul_ne_zero (pow_ne_zero n (inv_ne_zero hd)) hk,?_⟩
    · intro bad
      field_simp at bad
      exact det bad
    · intro x y
      rw [show a/d*x+b/d*y = d⁻¹*(a*x+b*y) by ring,
          show c/d*x+1*y = d⁻¹*(c*x+d*y) by field_simp,
          hom,matchK,mul_assoc]
  let recover (t : ↥S × ↥S × ↥S) : F × F × F :=
    let b := t.1.val
    let u := t.2.1.val
    let w := t.2.2.val
    let c := (w-b)/(u-w)
    (u*c,b,c)
  have rep : ∀ A : Sol P Q, ∃ t, recover t = A.val := by
    rintro ⟨⟨a,b,c⟩,det,k,_,h⟩
    change a * 1 ≠ b*c at det
    rw [mul_one] at det
    change ∀ x y, Q (a*x+b*y) (c*x+1*y) = k*P x y at h
    have h0 : Q b 1 = 0 := by simpa [p0] using h 0 1
    have hi : Q a c = 0 := by simpa [pi] using h 1 0
    have h1 : Q (a+b) (c+1) = 0 := by simpa [p1] using h 1 1
    have ni : a ≠ 0 ∨ c ≠ 0 := by
      by_cases h : c = 0
      · exact Or.inl (by rw [h,mul_zero] at det; exact det)
      exact Or.inr h
    have nn : a+b ≠ 0 ∨ c+1 ≠ 0 := by
      by_cases h : c+1 = 0
      · left
        intro he
        apply det
        linear_combination he - b*h
      exact Or.inr h
    obtain ⟨u,hu⟩ := slope _ _ ni hi
    obtain ⟨w,hw⟩ := slope _ _ nn h1
    have ne : u.val - w.val ≠ 0 := by
      intro e
      have e' := sub_eq_zero.mp e
      rw [e'] at hu
      apply det
      linear_combination (1+c)*hu - c*hw
    have eq : (w.val-b)/(u.val-w.val) = c := by
      apply (div_eq_iff ne).2
      linear_combination hu - hw
    refine ⟨(⟨b,roots b h0⟩,u,w),?_⟩
    simp [recover,eq,hu]
  let key := fun A => Classical.choose (rep A)
  have hkey : Function.Injective key := by
    intro A B h
    apply Subtype.ext
    exact (Classical.choose_spec (rep A)).symm.trans
      ((congrArg recover h).trans (Classical.choose_spec (rep B)))
  refine ⟨Finite.of_injective _ hkey,?_⟩
  have bound := Nat.card_le_card_of_injective key hkey
  simpa [Nat.card_prod,Nat.card_eq_fintype_card,pow_succ,mul_assoc] using bound
