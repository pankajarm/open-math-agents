import OMAStatements.S_arxiv_1904_12086_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_arxiv_1904_12086_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_12086_c2.main := by
  intro E hm hp hadd A B C ω hA hB hC F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu
    refine ⟨hp _, hm.monotone ?_⟩
    unfold norm2 at hu
    simp only [norm2, point]
    have hx : u.x^2 ≤ 1 := by linarith [sq_nonneg u.y, sq_nonneg u.z]
    have hy : u.y^2 ≤ 1 := by linarith [sq_nonneg u.x, sq_nonneg u.z]
    linarith only [sq_nonneg (2*v.y - ω*A*u.x), sq_nonneg (2*v.x + ω*B*u.y),
      sq_nonneg v.z, mul_le_mul_of_nonneg_left hx (sq_nonneg (ω*A)),
      mul_le_mul_of_nonneg_left hy (sq_nonneg (ω*B))]
  · intro x v t
    unfold F density
    congr 1
    simp only [flight]
    ring
  · rintro x v u p q ⟨hx,hy,_,he⟩
    unfold F density
    rw [← hadd, ← hadd]
    congr 1
    linarith only [he, congrArg (fun r => ω*x.x*r) hy, congrArg (fun r => ω*x.y*r) hx]
  · constructor
    · intro h
      let u : V := ⟨3/5, 4/5, 0⟩
      let n := normal A B C u
      let w : V := ⟨-n.x,-n.y,-n.z⟩
      have hu : norm2 u = 1 := by norm_num [norm2,u]
      have hs : specular n n w := by
        refine ⟨?_, -2, ?_⟩
        · simp [norm2,w]
        · simp only [w, flight, V.mk.injEq]
          exact ⟨by ring,by ring,by ring⟩
      have r := hm.injective (h u hu n w hs)
      have hfactor : ω * (A-B) * ((A+B)*C) = 0 := by
        simp only [w, n, norm2, point, normal, u] at r
        linarith only [r]
      have heq := (mul_eq_zero.mp hfactor).resolve_right (by positivity)
      simpa only [mul_eq_zero, sub_eq_zero] using heq
    · rintro hw u _ v w ⟨hs,t,rfl⟩
      unfold F density
      rw [← hs]
      rcases hw with hw|hw
      · simp [hw]
      · congr 1
        simp only [flight,normal,point,hw]
        ring
