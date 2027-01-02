import OMAStatements.S_mo_491172_c2
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ByContra

open OMA.S_mo_491172_c2

theorem OMA.solution : type_of% @OMA.S_mo_491172_c2.main := by
  intro H iH mH X Y B S pos sym comm adj
  have fac (f : H) (hf : f ∈ S) (g : H) (hg : g ∈ S) :
      B (D X Y f) g = 3/16 * B f g + B (L X Y f) (L X Y g) := by
    have c := congrArg (fun v => B v g) (comm f hf)
    have h := adj f hf g hg
    unfold R L at h
    unfold D L
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] at c h ⊢
    linarith only [c,h]
  refine ⟨fac, ?_, ?_⟩
  · intro f hf fn a ha
    have eq := fac f hf f hf
    rw [ha, map_smul, LinearMap.smul_apply, smul_eq_mul] at eq
    have pf := pos f fn
    by_cases hl : L X Y f = 0
    · rw [hl, map_zero] at eq
      have h : (a - 3/16) * B f f = 0 := by linarith
      have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right pf.ne')
      exact ⟨he.ge, iff_of_true he hl⟩
    · have h : 3/16 < a := by
        by_contra! h
        linarith [mul_le_mul_of_nonneg_right h pf.le, pos _ hl]
      exact ⟨h.le, iff_of_false h.ne' hl⟩
  · intro f hf g hg a b ha hb hab
    have h := fac f hf g hg
    have k := fac g hg f hf
    rw [ha, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [hb, map_smul, LinearMap.smul_apply, smul_eq_mul, sym g f,
      sym (L X Y g) (L X Y f)] at k
    have e : (a-b) * B f g = 0 := by linarith
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hab)
