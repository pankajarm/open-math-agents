import OMAStatements.S_mse_1457065_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_mse_1457065_c2

theorem OMA.solution : type_of% @OMA.S_mse_1457065_c2.main := by
  intro K _ ι n P w cycles bij alg HC GPC
  have filtered (hc : HC) (b : Fin n → ℚ) (d : Fin n → K)
      (hd : compareP P (ι ∘ d) = (fun i => (b i : ℂ))) :
      b ∈ cycles ↔ ∀ j, w j < 0 → d j = 0 := by
    constructor
    · intro hb
      obtain ⟨e,he,ef⟩ := alg b hb
      have eq := bij.1 (hd.trans he.symm)
      intro j hj
      have h : ι (d j) = ι (e j) := congrFun eq j
      rw [ef j hj,map_zero] at h
      by_contra nz
      have hc := congrArg ι (mul_inv_cancel₀ nz)
      simp [h] at hc
    · intro hf
      apply hc
      refine ⟨ι ∘ d,hd,?_⟩
      intro j hj
      change ι (d j) = 0
      rw [hf j hj,map_zero]
  refine ⟨filtered,?_,?_⟩
  · intro hc
    constructor
    · intro gp b d hd
      exact (filtered hc b d hd).1 (gp b d hd)
    · intro h b d hd
      exact (filtered hc b d hd).2 (h b d hd)
  · intro gp
    constructor
    · intro hc b d hd hf
      obtain ⟨e,he,_⟩ := alg b (hc b ⟨d,hd,hf⟩)
      have eq := bij.1 (he.trans hd.symm)
      exact fun j => ⟨e j,congrFun eq j⟩
    · rintro h b ⟨d,hd,hf⟩
      have existsCoord := h b d hd hf
      let e := fun j => Classical.choose (existsCoord j)
      have eq : ι ∘ e = d := funext (fun j => Classical.choose_spec (existsCoord j))
      exact gp b e (by rw [eq,hd])
