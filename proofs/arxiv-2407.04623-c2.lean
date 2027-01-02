import OMAStatements.S_arxiv_2407_04623_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2407_04623_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04623_c2.main := by
  intro X V _ _ _ g e f T dd φ sym pos ortho trans iden
  have form (x : X) (v : V) :
      0 ≤ (T + dd φ) x v ∧
      ((T + dd φ) x v = 0 ↔ ∃ r s : ℝ, v = r • e x + s • f x) := by
    obtain ⟨ee,ff,ef⟩ := ortho x
    have fe := (sym x (f x) (e x)).trans ef
    let w := v - (g x (e x) v • e x + g x (f x) v • f x)
    have proj : (T + dd φ) x v = g x w w := by
      rw [iden]
      unfold w
      simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul,ee,ff,ef,fe,sym x v (e x),sym x v (f x)]
      ring
    constructor
    · rw [proj]
      by_cases hw : w = 0
      · simp [hw]
      · exact (pos x w hw).le
    · constructor
      · intro h
        have hw : w = 0 := by
          apply Classical.byContradiction
          intro ne
          exact (pos x w ne).ne' (proj.symm.trans h)
        exact ⟨_,_,sub_eq_zero.mp hw⟩
      · rintro ⟨r,s,eq⟩
        rw [iden,eq]
        simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          smul_eq_mul,ee,ff,ef,fe]
        ring
  refine ⟨form,?_⟩
  intro deg invariant positive
  rw [←invariant φ]
  apply positive φ (fun x v => (form x v).1)
  intro x
  obtain ⟨v,hv⟩ := trans x
  refine ⟨v,lt_of_le_of_ne (form x v).1 ?_⟩
  intro h
  obtain ⟨r,s,eq⟩ := (form x v).2.mp h.symm
  exact hv r s eq
