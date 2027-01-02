import OMAStatements.S_arxiv_2603_17939_c2
open OMA.S_arxiv_2603_17939_c2
namespace ConicDisk

private theorem rim {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : Vec R) (h : frame a b) (u v : R) (hu : u^2+v^2 = 1) :
    frame (cross a b) (arc a b u v) := by
  obtain ⟨ha,hb,hab⟩ := h
  refine ⟨?_,?_,?_⟩
  · rw [show dot (cross a b) (cross a b) = dot a a * dot b b - dot a b ^ 2 by
          simp only [dot,cross]; ring, ha,hb,hab]
    ring
  · rw [show dot (arc a b u v) (arc a b u v) =
          u^2 * dot b b + v^2 * dot a a - 2*u*v*dot a b by
          simp only [dot,arc]; ring, ha,hb,hab]
    simpa using hu
  · simp only [dot,cross,arc]
    ring

end ConicDisk

open ConicDisk in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17939_c2.main := by
  intro R _ _ _
  refine ⟨?_,?_,rim,?_⟩
  · rintro ⟨x,y,z⟩ h
    simp only [dot] at h
    have s (t : R) (ht : t*t ≤ 0) : t = 0 :=
      (mul_eq_zero.mp (le_antisymm ht (mul_self_nonneg t))).elim id id
    have := mul_self_nonneg x
    have := mul_self_nonneg y
    have := mul_self_nonneg z
    rw [s x (by nlinarith), s y (by nlinarith), s z (by nlinarith)]
  · intro u v
    dsimp only [diskRe,diskIm,dot]
    refine ⟨?_,by ring,by ring,?_⟩
    · have h : 0 < (1+u^2+v^2)^2 := by positivity
      convert h using 1
      ring
    · intro h
      have e : 1-u^2+v^2 = 2*v*v := by linarith
      have f : 1+u^2-v^2 = 2*u*u := by linarith
      rw [e,f,show -2*u*v = -2*v*u by ring]
      exact ⟨rfl,rfl⟩
  intro Y σ F ψ free eqv maxU tests
  obtain ⟨a,b,hab,top⟩ := maxU
  obtain ⟨avg,bound,submean⟩ := tests a b hab
  have le := bound (ψ (F a b)) fun u v hv => top _ _ (rim a b hab u v hv)
  have same (u v : R) (h : u^2+v^2 = 1) :
      F (cross a b) (arc a b u v) = F a b := by
    by_contra ne
    obtain ⟨g,h0,hp,_,pos,ineq⟩ := submean _ ne
    have hp' := pos ⟨u,v,h,hp⟩
    rw [h0,sub_zero] at ineq
    exact (not_lt_of_ge le) (lt_of_le_of_lt ineq (sub_lt_self _ hp'))
  have plus : arc a b 1 0 = b := by simp [arc]
  have minus : arc a b (-1) 0 = negV b := by simp [arc,negV]
  have pp := same 1 0 (by ring)
  have pm := same (-1) 0 (by ring)
  have pair := rim a b hab 1 0 (by ring)
  rw [plus] at pp pair
  rw [minus] at pm
  exact free (F (cross a b) b) ((eqv _ _ pair).symm.trans (pm.trans pp.symm))
