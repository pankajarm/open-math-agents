import OMAStatements.S_mo_458564_c2
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_458564_c2

variable {R : Type} [Ring R]

private def rowMem (I : Mat R → Prop) (x y : R) := I ((x,y),(0,0))

private theorem splitRows (I : Mat R → Prop) (h : leftIdeal I) (x y z w : R) :
    I ((x,y),(z,w)) ↔ rowMem I x y ∧ rowMem I z w := by
  constructor
  · intro hm
    constructor
    · simpa [rowMem,times,combine] using h.2.2 ((1,0),(0,0)) _ hm
    · simpa [rowMem,times,combine] using h.2.2 ((0,1),(0,0)) _ hm
  · rintro ⟨h₁,h₂⟩
    unfold rowMem at h₁ h₂
    have ht := h.2.2 ((0,0),(1,0)) _ h₂
    simpa [plus,times,combine] using h.2.1 _ _ h₁ ht

private theorem rows (ht : twoGen R) (I : Mat R → Prop) (h : leftIdeal I) :
    ∃ p q r s u v : R, rowMem I p q ∧ rowMem I r s ∧ rowMem I 0 u ∧ rowMem I 0 v ∧
    ∀ x y, rowMem I x y → ∃ a b c d : R, x = a*p+b*r ∧ y = a*q+b*s+(c*u+d*v) := by
  have add (x y z w : R) (h₁ : rowMem I x y) (h₂ : rowMem I z w) :
      rowMem I (x+z) (y+w) := by
    unfold rowMem at *
    simpa [plus] using h.2.1 _ _ h₁ h₂
  have scale (a x y : R) (hx : rowMem I x y) : rowMem I (a*x) (a*y) := by
    unfold rowMem at *
    simpa [times,combine] using h.2.2 ((a,0),(0,0)) _ hx
  have h₀ : rowMem I 0 0 := h.1
  obtain ⟨p,r,⟨q,hq⟩,⟨s,hs⟩,spanX⟩ :=
    ht (fun x => ∃ y, rowMem I x y) ⟨0,h₀⟩
      (by rintro x z ⟨y,hy⟩ ⟨w,hw⟩; exact ⟨_,add x y z w hy hw⟩)
      (by rintro a x ⟨y,hy⟩; exact ⟨_,scale a x y hy⟩)
  obtain ⟨u,v,hu,hv,spanY⟩ := ht (rowMem I 0) h₀
    (by intro y w hy hw; simpa using add 0 y 0 w hy hw)
    (by intro a y hy; simpa using scale a 0 y hy)
  refine ⟨p,q,r,s,u,v,hq,hs,hu,hv,?_⟩
  intro x y hxy
  obtain ⟨a,b,he⟩ := spanX x ⟨y,hxy⟩
  have hrow := add _ _ _ _ (scale a p q hq) (scale b r s hs)
  have hy : rowMem I 0 (y-(a*q+b*s)) := by
    have hn := scale (-1) _ _ hrow
    simpa [← he,sub_eq_add_neg] using add _ _ _ _ hxy hn
  obtain ⟨c,d,hcd⟩ := spanY _ hy
  refine ⟨a,b,c,d,he,?_⟩
  rw [← hcd,add_comm,sub_add_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_458564_c2.main := by
  intro R _ ht I h
  obtain ⟨p,q,r,s,u,v,hq,hs,hu,hv,span⟩ := rows ht I h
  refine ⟨((p,q),(r,s)),((0,u),(0,v)),
    (splitRows I h _ _ _ _).mpr ⟨hq,hs⟩,(splitRows I h _ _ _ _).mpr ⟨hu,hv⟩,?_⟩
  rintro ⟨⟨x,y⟩,⟨z,w⟩⟩ hX
  obtain ⟨hx,hz⟩ := (splitRows I h _ _ _ _).mp hX
  obtain ⟨a,b,c,d,ex,ey⟩ := span x y hx
  obtain ⟨e,f,g,l,ez,ew⟩ := span z w hz
  refine ⟨((a,b),(e,f)),((c,d),(g,l)),?_⟩
  simp [plus,times,combine,ex,ey,ez,ew]
