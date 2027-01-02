import OMAStatements.S_mo_347468_c2
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_347468_c2

theorem OMA.solution : type_of% @OMA.S_mo_347468_c2.main := by
  intro A B I _ _ _ _ j c ω inj sj sw ww comm anti central F H N M hj hw nj nw e a φ E
  have undo (x : A) : φ x * ω = j x := by
    dsimp [φ]
    rw [mul_assoc,ww,mul_one]
  have one : Function.Injective φ := by
    intro x y h
    apply inj
    rw [← undo,← undo,h]
  have prod (x y : A) : φ x * φ y = j (x*y) := by
    dsimp [φ]
    rw [← mul_assoc, mul_assoc (j x) ω,comm,← mul_assoc, mul_assoc,ww,mul_one,map_mul]
  have skew (x : A) : star (φ x) = φ (star x) := by
    dsimp [φ]
    rw [star_mul,sw,sj,comm]
  have neg (x : A) : φ (-x) = -φ x := by simp [φ]
  have diff (x y : A) : φ x - φ y = j (x-y)*ω := by simp [φ,sub_mul]
  have new (x : A) (k : Fin 8) : φ x * c k = -(c k * φ x) := by
    have ec := (central (j x)).mpr ⟨x,rfl⟩ k
    dsimp [φ]
    rw [mul_assoc,anti,mul_neg,← mul_assoc,ec,mul_assoc]
  refine ⟨?_,?_,fun x y => by rw [diff,nw,nj]⟩
  · rintro x ⟨hx,hs,hr,he⟩
    refine ⟨by rw [prod,hx,map_neg,map_one], by rw [skew,hs,neg],
      by rw [diff,hw,hj]; exact hr, ?_⟩
    rintro (k|i)
    · exact new x k
    · change φ x * φ (e i) = -(φ (e i)*φ x)
      rw [prod,prod,he,map_neg]
  · rintro y ⟨hy,hs,hr,he⟩
    have ec (k : Fin 8) : y*ω*c k = c k*(y*ω) := by
      have hk : y*c k = -(c k*y) := he (.inl k)
      rw [mul_assoc,anti,mul_neg,← mul_assoc,hk,neg_mul,neg_neg,mul_assoc]
    obtain ⟨x,hx⟩ := (central _).mp ec
    have ex : φ x = y := by dsimp [φ]; rw [hx,mul_assoc,ww,mul_one]
    refine ⟨x,⟨?_,ex⟩,fun z hz => one (hz.2.trans ex.symm)⟩
    refine ⟨?_,?_,?_,?_⟩
    · apply inj
      rw [← prod,ex,hy,map_neg,map_one]
    · apply one
      rw [← skew,ex,hs,neg,ex]
    · rw [← ex,diff,hw,hj] at hr
      exact hr
    · intro i
      apply inj
      have hi : y*φ (e i) = -(φ (e i)*y) := he (.inr i)
      rw [← prod,map_neg,← prod,ex,hi]
