import OMAStatements.S_arxiv_2505_09535_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2505_09535_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_09535_c2.main := by
  intro H κ law N a b c d z hN det hc hz
  have base := law a b c d z det hz
  have dilate (k : Int) (hk : 0 < k) (h : k ∣ c) :
      D H k (act a b c d z) = (c*z+d)^2 * D H k z + κ*c*(c*z+d) := by
    obtain ⟨e,he⟩ := h
    have det' : a*d - (k*b)*e = 1 := by
      rw [he] at det
      convert det using 1
      ring
    have him : 0 < ((k : ℂ)*z).im := by
      simpa [Complex.mul_im] using mul_pos (show (0:ℝ) < k by exact_mod_cast hk) hz
    have arg : (k : ℂ) * act a b c d z = act a (k*b) e d (k*z) := by
      unfold act
      rw [he, Int.cast_mul, Int.cast_mul, ← mul_div_assoc]
      congr 1 <;> ring
    unfold D
    rw [arg, law a (k*b) e d _ det' him, he, Int.cast_mul]
    ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl
  · simp only [potential, if_true, base, dilate 2 (by decide) hc]
    ring
  · have h3 := dilate 3 (by decide) hc
    norm_num [potential, base, h3]
    ring
  · have h2 := dilate 2 (by decide) (dvd_trans (by decide : (2:Int) ∣ 4) hc)
    have h4 := dilate 4 (by decide) hc
    norm_num [potential, base, h2, h4]
    ring
  · have h2 := dilate 2 (by decide) (dvd_trans (by decide : (2:Int) ∣ 6) hc)
    have h3 := dilate 3 (by decide) (dvd_trans (by decide : (3:Int) ∣ 6) hc)
    have h6 := dilate 6 (by decide) hc
    norm_num [potential, base, h2, h3, h6]
    ring
