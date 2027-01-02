import OMAStatements.S_mo_160154_c2
import Mathlib.Data.Complex.Basic

open OMA.S_mo_160154_c2

private theorem matrix_hits (u w : Vec) (h : u ≠ 0) : ∃ M, act M u = w := by
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun e => h (Prod.ext h1 e)
    exact ⟨((0,w.1/u.2),(0,w.2/u.2)), by simp [act, div_mul_cancel₀ _ h2]⟩
  · exact ⟨((w.1/u.1,0),(w.2/u.1,0)), by simp [act, div_mul_cancel₀ _ h1]⟩

theorem OMA.solution : type_of% @OMA.S_mo_160154_c2.main := by
  intro X A hconst hsep
  refine ⟨?_, ?_, ?_⟩
  · intro x U hU v hv w
    have h : U.symm v ≠ 0 := by
      intro e
      apply hv
      simpa [hU.1] using congrArg U e
    obtain ⟨M,hM⟩ := matrix_hits (U.symm v) (U.symm w) h
    exact ⟨_, hconst M, by simp [rep, hM]⟩
  · intro x
    let S : Vec ≃ Vec := ⟨Prod.swap, Prod.swap, fun _ => rfl, fun _ => rfl⟩
    have hs : isBasis S := by
      refine ⟨rfl, fun v w => ?_⟩
      exact add_comm _ _
    refine ⟨S, hs, _, hconst ((1,0),(0,0)), (1,0), ?_⟩
    simp [rep, act, S]
  · intro x y U V hU hV
    constructor
    · rintro ⟨T,hT,h⟩
      by_contra hne
      obtain ⟨f,hf,hx,hy⟩ := hsep x y hne
      have he := h f hf (1,0)
      simp [rep, hx, hy, act] at he
      change U 0 = ((1,0) : Vec) at he
      have hz := congrArg Prod.fst (hU.1.symm.trans he)
      exact zero_ne_one hz
    · rintro rfl
      refine ⟨U.symm.trans V, ⟨?_, ?_⟩, ?_⟩
      · have hz : U.symm 0 = 0 := U.injective ((U.apply_symm_apply _).trans hU.1.symm)
        simp [hz, hV.1]
      · intro v w
        simp only [Equiv.trans_apply, hV.2]
        simpa using (hU.2 (U.symm v) (U.symm w)).symm
      · intro f hf v
        simp [rep]
