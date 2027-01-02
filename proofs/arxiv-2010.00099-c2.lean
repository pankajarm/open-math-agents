import OMAStatements.S_arxiv_2010_00099_c2
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2010_00099_c2

private theorem canc {M : Type} [AddCommGroup M] [Module ℚ M]
    (r : ℚ) (hr : r ≠ 0) (x : M) (h : r • x = 0) : x = 0 := by
  have hh := congrArg (fun y : M => r⁻¹ • y) h
  simpa only [← mul_smul,inv_mul_cancel₀ hr,one_smul,smul_zero] using hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00099_c2.main := by
  intro X M P _ _ _ _ p V δ box T μ hd hr split hμ
  have low : Submodule.span ℚ (p '' V) ≤ LinearMap.ker δ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy⟩ := hr x hx
    have e := hd y
    rw [hy, map_smul, map_smul, box.map_smul, LinearMap.smul_apply,
      ← hd, ← mul_smul] at e
    apply LinearMap.mem_ker.mpr
    apply canc ((-2:ℚ)-(-2)*(-2)) (by norm_num)
    rw [sub_smul, e, sub_self]
  have iff0 : ∀ z, z ∈ Submodule.span ℚ (p '' V) ↔ δ z = 0 := by
    intro z
    constructor
    · exact fun h => low h
    · intro hz
      obtain ⟨a,b,rfl,ha,hb⟩ := split z
      have hzero : δ a = 0 := low ha
      rw [map_add,hzero,zero_add] at hz
      have h := hμ b hb
      rw [hz,map_zero] at h
      rw [canc 2 (by norm_num) b h.symm, add_zero]
      exact ha
  refine ⟨iff0, ?_⟩
  intro x
  rw [iff0,hd]
