import OMAStatements.S_mo_187589_c2
import Mathlib.Tactic.Linarith

open OMA.S_mo_187589_c2
open scoped ContDiff

namespace TamingPath

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : I → I → Set E} {g : I → I → E → E} {A B : Forms I E}

private lemma plus (h : ClosedFamily U g A) (k : ClosedFamily U g B) :
    ClosedFamily U g (A + B) := by
  refine ⟨fun i => (h.1 i).add (k.1 i), ?_, ?_⟩
  · intro i x
    change extDeriv (A i + B i) x = 0
    rw [extDeriv_add ((h.1 i).differentiable (by simp) x)
      ((k.1 i).differentiable (by simp) x), h.2.1, k.2.1, add_zero]
  · intro i j x hx v
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      h.2.2 i j x hx v, k.2.2 i j x hx v]

private lemma scale (a : ℝ) (h : ClosedFamily U g A) : ClosedFamily U g (a • A) := by
  refine ⟨fun i => (h.1 i).const_smul a, ?_, ?_⟩
  · intro i x
    change extDeriv (a • A i) x = 0
    rw [extDeriv_smul, h.2.1, smul_zero]
  · intro i j x hx v
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, h.2.2 i j x hx v]

end TamingPath

open TamingPath

theorem OMA.solution : type_of% @OMA.S_mo_187589_c2.main := by
  intro I E _ _ U g J A B C r s hA hB hC a c b hrs
  have k := plus hC (scale s hB)
  have d : Tames J (C + s • B) := by
    intro i x v hv
    have hc := c i x v hv
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hc ⊢
    exact lt_of_lt_of_le hc (add_le_add_right (mul_le_mul_of_nonneg_right hrs (b i x v)) _)
  let D : ℝ → Forms I E := fun t => (1-t) • A + t • (C + s • B)
  refine ⟨D, by simp [D], by simp [D], ?_, ?_⟩
  · intro i
    exact ((contDiff_const.sub contDiff_fst).smul (hA.1 i).snd').add
      (contDiff_fst.smul (k.1 i).snd')
  · intro t ht
    have m : Tames J (D t) := by
      intro i x v hv
      have p := a i x v hv
      have q := d i x v hv
      change 0 < ((1-t) • A i x + t • (C + s • B) i x) (pair v (J i x v))
      rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · simpa [← ht0] using p
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) p.le) (mul_pos ht0 q)
    refine ⟨plus (scale (1-t) hA) (scale t k), m, ?_⟩
    intro i x v hv
    by_contra ne
    exact (m i x v ne).ne' (hv (J i x v))
