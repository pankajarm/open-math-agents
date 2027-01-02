import OMAStatements.S_arxiv_2009_05864_c2
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2009_05864_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05864_c2.main := by
  intro A B _ _ L R lift h k
  constructor
  · intro inv
    have pair : ∀ x y, sectionOf L R h x → sectionOf L R k y →
        L (x*y) = R (x*y) := by
      intro x y hx hy
      unfold sectionOf at *
      rw [map_mul, map_mul, hx, hy, mul_mul_mul_comm, inv, one_mul]
    obtain ⟨a,la,ra⟩ := lift h 1
    obtain ⟨b,lb,rb⟩ := lift k 1
    let e := 1-a*b
    have le : L e = 0 := by simp [e, la, lb, inv]
    have re : R e = 0 := by simp [e, ra, rb]
    have he (w : B) : sectionOf L R w e := by simp [sectionOf, le, re]
    have ha : sectionOf L R h (a*(1+e)) := by simp [sectionOf, la, ra, le, re]
    have hb : sectionOf L R k b := by simp [sectionOf, lb, rb]
    refine ⟨pair, a*(1+e), b, e, e, ha, hb, he h, he k, ?_, ?_⟩
    · unfold e
      ring
    · intro z hz
      refine ⟨pair z b hz hb, pair z e hz (he k), ?_⟩
      unfold e
      ring
  · rintro ⟨pair,x,y,u,v,hx,hy,hu,hv,frame,_⟩
    unfold sectionOf at hx hy hu hv
    calc
      h*k = h*k*R (x*y+u*v) := by rw [frame, map_one, mul_one]
      _ = L (x*y+u*v) := by
        simp only [map_add, map_mul, hx, hy, hu, hv]
        ring
      _ = 1 := by rw [frame, map_one]
