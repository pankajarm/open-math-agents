import OMAStatements.S_mo_370686
import Mathlib

namespace OMA.W231b
open OMA.S_mo_370686

noncomputable def pp : Fin 3 → ℝ := ![1/2, 1/4, 1/4]
noncomputable def KK : Fin 3 → Fin 2 → ℝ := ![![1/2, 1/2], ![1, 0], ![0, 1]]
noncomputable def Kid : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 1 else 0

lemma law_pp : IsLaw pp := by
  refine ⟨?_, ?_⟩
  · intro a; fin_cases a <;> simp [pp]
  · rw [tsum_fintype]; simp [pp, Fin.sum_univ_succ]; norm_num

lemma law_KK (x : Fin 3) : IsLaw (KK x) := by
  refine ⟨?_, ?_⟩
  · intro a; fin_cases x <;> fin_cases a <;> simp [KK]
  · rw [tsum_fintype]; fin_cases x <;> norm_num [KK, Fin.sum_univ_succ]

lemma law_Kid (x : Fin 3) : IsLaw (Kid x) := by
  refine ⟨?_, ?_⟩
  · intro a; simp only [Kid]; split_ifs <;> norm_num
  · rw [tsum_fintype]; simp [Kid]

lemma push_id : push pp Kid = pp := by
  funext b
  simp only [push, Kid, tsum_fintype]
  simp

lemma push_KK : push pp KK = fun _ => 1/2 := by
  funext b
  simp only [push, tsum_fintype]
  fin_cases b <;> simp [pp, KK, Fin.sum_univ_succ] <;> norm_num

lemma div0 : divergence (KK 0) (fun _ => 1/2) = 0 := by
  simp only [divergence, tsum_fintype]
  simp [KK, Fin.sum_univ_succ]

lemma div1 : 0 < divergence (KK 1) (fun _ => 1/2) := by
  simp only [divergence, tsum_fintype]
  simp [KK, Fin.sum_univ_succ]

end OMA.W231b

open OMA.W231b in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  intro h
  obtain ⟨mix, -, H⟩ := h (Fin 3) (Fin 2) pp Kid Kid KK law_pp law_Kid law_Kid law_KK
  have hq : (fun z => mix * OMA.S_mo_370686.push pp Kid z
      + (1 - mix) * OMA.S_mo_370686.push pp Kid z) = pp := by
    funext z; rw [push_id]; ring
  have H' := H 0 1
  simp only [hq, push_KK] at H'
  have := H' (by simp [pp]) (by rw [push_id]; simp [pp]; nlinarith)
  rw [div0] at this
  exact absurd (le_antisymm this bot_le) (ne_of_gt div1)
