import OMAStatements.S_mo_94425_c2
import Mathlib

namespace Y6Lev
open OMA.S_mo_94425_c2 Matrix CongruenceSubgroup

lemma det_mod (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (γ 0 0 : ZMod N) * (γ 1 1 : ZMod N) - (γ 0 1 : ZMod N) * (γ 1 0 : ZMod N) = 1 := by
  have h := γ.det_coe
  rw [Matrix.det_fin_two] at h
  have := congrArg (Int.cast : ℤ → ZMod N) h
  push_cast at this
  exact this

lemma red_e1 (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    red N γ *ᵥ ![1, 0] = ![(γ 0 0 : ZMod N), (γ 1 0 : ZMod N)] := by
  funext i; fin_cases i <;> simp [red, mulVec, dotProduct, Fin.sum_univ_two]

lemma red_apply (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ZMod N) :
    red N γ *ᵥ v = ![(γ 0 0 : ZMod N) * v 0 + (γ 0 1 : ZMod N) * v 1,
      (γ 1 0 : ZMod N) * v 0 + (γ 1 1 : ZMod N) * v 1] := by
  funext i; fin_cases i <;> simp [red, mulVec, dotProduct, Fin.sum_univ_two]

end Y6Lev

open Y6Lev OMA.S_mo_94425_c2 Matrix CongruenceSubgroup in
theorem OMA.solution : type_of% @OMA.S_mo_94425_c2.main := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun γ => ?_, fun γ => ?_, fun γ => ?_, (Gamma1_is_congruence N).finiteIndex,
    (Gamma0_is_congruence N).finiteIndex, (Gamma_is_cong_sub N).finiteIndex⟩
  · rw [Gamma1_mem, red_e1]
    constructor
    · rintro ⟨h0, -, h2⟩
      rw [h0, h2]
    · intro h
      have h0 : (γ 0 0 : ZMod N) = 1 := by simpa using congrFun h 0
      have h2 : (γ 1 0 : ZMod N) = 0 := by simpa using congrFun h 1
      have hd := det_mod N γ
      rw [h0, h2] at hd
      refine ⟨h0, by simpa using hd, h2⟩
  · rw [Gamma0_mem, red_e1]
    constructor
    · intro h
      refine ⟨(γ 0 0 : ZMod N), ?_⟩
      rw [h]; funext i; fin_cases i <;> simp
    · rintro ⟨k, hk⟩
      simpa using congrFun hk 1
  · rw [Gamma_mem]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩ v
      rw [red_apply, h0, h1, h2, h3]
      funext i; fin_cases i <;> simp
    · intro h
      have a := h ![1, 0]
      have b := h ![0, 1]
      rw [red_apply] at a b
      have a0 := congrFun a 0
      have a1 := congrFun a 1
      have b0 := congrFun b 0
      have b1 := congrFun b 1
      simp at a0 a1 b0 b1
      exact ⟨a0, b0, a1, b1⟩
