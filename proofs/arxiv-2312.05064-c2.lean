import OMAStatements.S_arxiv_2312_05064_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2312_05064_c2

private theorem falling (u v : ℝ) (hu : 3 ≤ u) (huv : u ≤ v) :
    v^3 * (4 - v) ≤ u^3 * (4-u) := by
  have h (n : Nat) := pow_le_pow_left₀ (show 0 ≤ u-3 by linarith)
    (show u-3 ≤ v-3 by linarith) n
  linarith only [h 2, h 3, h 4]

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_05064_c2.main := by
  intro a V M ok ha _ heq T ht hv hm split low high
  have zero : M T = 0 := by linarith
  refine ⟨zero, ?_, ?_⟩
  · intro S hs hzero
    obtain ⟨v₁,m₁,o₁⟩ := split S T hs ht
    obtain ⟨v₂,m₂,o₂⟩ := split T S ht hs
    rw [Set.inter_comm T S] at v₂ m₂
    have hl := low _ o₂ (fun _ hp => hp.1)
    have hh := high _ o₁ (fun _ hp => le_of_not_ge hp.2)
    apply le_of_mul_le_mul_left _ (show 0 < a - 3 by linarith)
    rw [v₁,v₂,mul_add,mul_add]
    linarith only [m₁,m₂,hzero,zero,hl,hh]
  · have h₁ : 3.6785 ≤ a := by
      apply le_of_not_ge
      intro h
      have hf := falling _ _ ha.le h
      linarith only [hf,heq]
    have h₂ : a ≤ 3.6786 := by
      apply le_of_not_ge
      intro h
      have hf := falling _ _ (show (3:ℝ) ≤ 3.6786 by norm_num) h
      linarith only [hf,heq]
    have h₃ := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.6785 by norm_num) h₁ 3
    have h₄ := pow_le_pow_left₀ (show (0:ℝ) ≤ a by linarith) h₂ 3
    constructor
    · linarith only [h₃,hv]
    constructor <;> linarith only [h₄,hv]
