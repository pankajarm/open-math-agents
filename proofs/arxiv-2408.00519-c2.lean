import OMAStatements.S_arxiv_2408_00519_c2
import Mathlib

namespace W04a

open OMA.S_arxiv_2408_00519_c2

/-- The lower boundary function α²/6 + (α/2)|b| of 𝔅. -/
noncomputable def f (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 / 6 + p.1 / 2 * |p.2.2.2|

lemma f_cont : Continuous f := by
  unfold f; fun_prop

/-- The straightened set {α > 0, c > 0}. -/
def T : Set (ℝ × ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2.2.1}

lemma T_convex : Convex ℝ T := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases hs.lt_or_eq with h | h
    · have := mul_pos h hx.1; nlinarith [mul_nonneg ht hy.1.le]
    · subst h; simp at hst; subst hst; simpa using hy.1
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases hs.lt_or_eq with h | h
    · have := mul_pos h hx.2; nlinarith [mul_nonneg ht hy.2.le]
    · subst h; simp at hst; subst hst; simpa using hy.2

lemma T_ne : T.Nonempty := ⟨(1, 0, 1, 0), by norm_num [T]⟩

/-- Shift the a-coordinate by `c`. -/
def sh (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2.1 + c, p.2.2.2)

noncomputable def e : paramB ≃ₜ T where
  toFun p := ⟨sh (-f p.1) p.1, by
    obtain ⟨p, h1, h2⟩ := p
    refine ⟨h1, ?_⟩
    simp only [sh, f]; linarith⟩
  invFun q := ⟨sh (f q.1) q.1, by
    obtain ⟨q, h1, h2⟩ := q
    refine ⟨h1, ?_⟩
    simp only [sh, f]; linarith⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    apply Subtype.ext
    obtain ⟨x, y, z, w⟩ := p
    simp only [sh, f]; ext <;> simp; ring
  right_inv q := by
    obtain ⟨q, hq⟩ := q
    apply Subtype.ext
    obtain ⟨x, y, z, w⟩ := q
    simp only [sh, f]; ext <;> simp; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hf : Continuous fun p : paramB => f p.1 := f_cont.comp continuous_subtype_val
    unfold sh
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hf : Continuous fun p : T => f p.1 := f_cont.comp continuous_subtype_val
    unfold sh
    fun_prop

end W04a

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_00519_c2.main := by
  have : ContractibleSpace W04a.T := W04a.T_convex.contractibleSpace W04a.T_ne
  exact W04a.e.contractibleSpace
