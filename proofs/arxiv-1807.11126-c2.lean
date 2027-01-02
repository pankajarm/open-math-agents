import OMAStatements.S_arxiv_1807_11126_c2
open OMA.S_arxiv_1807_11126_c2

namespace TwoDoublets

variable {K : Type} [Field K] [CharZero K]

set_option maxHeartbeats 800000 in
private theorem middle (a b : K) (v : V K) :
    (s3 a b v).pm = (a^2-b^2+1)*v.pm - 2*a*v.mp ∧
    (s3 a b v).mp = 2*a*v.pm - (a^2-b^2+1)*v.mp := by
  simp [s3, cubic, L, Q, addV, subV, leftE, rightE]
  constructor <;> ring

private theorem diagonal (a b : K) (hab : a+b=1) (ha : a ≠ 0)
    (v : V K) (c : K) (e : s3 a b v = scale c v) : v.pm = v.mp := by
  obtain ⟨h,k⟩ := middle a b v
  have g : a^2-b^2+1 = 2*a := by
    rw [show b = 1-a from eq_sub_of_add_eq' hab]
    ring
  rw [g,e] at h k
  change c*v.pm = _ at h
  change c*v.mp = _ at k
  have eq : c * (v.pm-v.mp) = 0 := by rw [mul_sub,h,k,sub_self]
  rcases mul_eq_zero.mp eq with hc|hv
  · rw [hc,zero_mul,← mul_sub] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (mul_ne_zero (by norm_num) ha))
  · exact sub_eq_zero.mp hv

private theorem wall (x y : K) (s : x+y=5) (nx : x ≠ 1) : defect x y := by
  have sum : (x-1)+(y-3)=1 := by
    calc
      _ = x+y-4 := by ring
      _ = 1 := by rw [s]; norm_num
  intro span
  have bad := span ⟨0,1,0,0⟩ (fun v => v.pm = v.mp)
    (diagonal _ _ sum (sub_ne_zero.mpr nx))
    (fun v w hv hw => congrArg₂ (· + ·) hv hw)
    (fun c v hv => congrArg (c * ·) hv)
  exact one_ne_zero bad

end TwoDoublets

open TwoDoublets in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11126_c2.main := by
  intro K _ _
  refine ⟨middle, wall, wall _ _ (by norm_num) (by norm_num), ?_⟩
  intro R _ _ _ ι inj I o u x y x0 y0 sector reach ivp
  obtain ⟨t,eq⟩ := ivp 5 (by rw [x0,y0]; norm_num) reach
  have pos : t ≠ o := by
    intro h
    rw [h,x0,y0] at eq
    norm_num at eq
  have lt := sector t pos
  refine ⟨t,pos,lt,eq,wall _ _ ?_ ?_⟩
  · rw [← map_add, eq, map_ofNat]
  · intro hx
    have he : x t = 1 := inj (hx.trans (map_one ι).symm)
    linarith
