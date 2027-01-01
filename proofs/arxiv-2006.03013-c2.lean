import OMAStatements.S_arxiv_2006_03013_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

open OMA.S_arxiv_2006_03013_c2

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013_c2.main := by
  intro K V _ _ _ a b i p T P ha _ inj surj exactness sub quot wt
  have ker (x : K) : p (i x) = 0 := (exactness _).mpr ⟨x,rfl⟩
  obtain ⟨v,pv⟩ := surj 1
  have pt : p (T v-b • v) = 0 := by
    rw [map_sub, map_smul, quot, smul_eq_mul, sub_self]
  obtain ⟨u,hu⟩ := (exactness _).mp pt
  have start : defect i p T b u := by
    refine ⟨v,pv,?_⟩
    rw [hu]
    abel
  have changeLift (r : K) (z : V) (hz : T z = b • z+i r) (t : K) :
      T (z+i t) = b • (z+i t) + i (r+(a-b)*t) := by
    rw [map_add, sub, hz, smul_add, sub_mul, map_add, map_sub,
      ← smul_eq_mul b t, map_smul]
    abel
  have classify (r : K) (hr : defect i p T b r) (w : K) :
      defect i p T b w ↔ ∃ t, w = r+(a-b)*t := by
    obtain ⟨z,hz,tz⟩ := hr
    constructor
    · rintro ⟨y,hy,ty⟩
      obtain ⟨t,ht⟩ := (exactness (y-z)).mp (by rw [map_sub,hy,hz,sub_self])
      have yt : y = z+i t := by rw [ht]; abel
      rw [yt,changeLift r z tz t] at ty
      exact ⟨t,inj (add_left_cancel ty.symm)⟩
    · rintro ⟨t,rfl⟩
      exact ⟨z+i t, by rw [map_add,hz,ker,add_zero], changeLift r z tz t⟩
  refine ⟨?_,⟨u,start⟩,classify,?_,?_,?_⟩
  · intro j hj y
    obtain ⟨idp,lo,hi⟩ := wt j hj
    obtain ⟨t,ht⟩ := (exactness _).mp (hi y)
    rw [← idp y, ← ht, lo]
  · intro neq
    apply (classify u start 0).mpr
    refine ⟨-u/(a-b),?_⟩
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr neq), add_neg_cancel]
  · intro eq
    refine ⟨u,start,?_⟩
    intro w hw
    obtain ⟨t,ht⟩ := (classify u start w).mp hw
    simpa [eq] using ht
  · intro r
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro ⟨x,y⟩ ⟨z,t⟩ h
      simp only [jordan, Prod.mk.injEq] at h
      obtain rfl := mul_left_cancel₀ ha h.2
      exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h.1)) rfl
    · rintro ⟨x,y⟩
      refine ⟨((x-r*(y/a))/a,y/a),?_⟩
      simp [jordan, mul_div_cancel₀ _ ha]
    · intro w
      simp [jordan, eq_comm]
