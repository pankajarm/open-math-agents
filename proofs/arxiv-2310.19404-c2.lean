import OMAStatements.S_arxiv_2310_19404_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2310_19404_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_19404_c2.main := by
  intro V _ _ B L n g hn hg sym pos adj x y z hx hy hz v
  have big : 2 < g := by rcases hg with h|h <;> linarith
  have orth (a b : V) (s t : ℝ) (ha : L a = s • a) (hb : L b = t • b)
      (ne : s ≠ t) : B a b = 0 := by
    have h := adj a b
    rw [ha,hb,map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul] at h
    exact (mul_eq_zero.mp (show (s-t)*B a b = 0 by linarith)).resolve_left (sub_ne_zero.mpr ne)
  have x0 : L x = (0:ℝ) • x := by rw [zero_smul,hx]
  have xy := orth x y 0 n x0 hy hn.ne
  have xz := orth x z 0 _ x0 hz (by nlinarith)
  have yz := orth y z n _ hy hz (by nlinarith)
  have nn (a : V) : 0 ≤ B a a := by
    by_cases h : a = 0
    · simp [h]
    · exact (pos a h).le
  have negative (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : B (L v) v < g*n * B v v := by
    have c : 0 < g*n := by nlinarith
    have d : 0 < (g-1)*n := by nlinarith
    have a1 := mul_nonneg c.le (nn x)
    have a2 := mul_nonneg d.le (nn y)
    have a3 := mul_nonneg hn.le (nn z)
    dsimp [v]
    simp only [map_add,LinearMap.add_apply,hx,hy,hz,map_zero,LinearMap.zero_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul,sym y x,sym z x,sym z y,xy,xz,yz]
    rcases h with h|h|h
    · linarith [mul_pos c (pos x h)]
    · linarith [mul_pos d (pos y h)]
    · linarith [mul_pos hn (pos z h)]
  refine ⟨?_,negative⟩
  intro hv
  by_contra bad
  have t := negative (by simpa only [not_and_or] using bad)
  simp [hv] at t
