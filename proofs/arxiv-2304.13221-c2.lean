import OMAStatements.S_arxiv_2304_13221_c2
import Mathlib

open OMA.S_arxiv_2304_13221_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221_c2.main := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro Φ Ψ ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨fun x t => f x (g x t), fun u x => ?_⟩
    simp only [Function.comp, hf, hg]
  · rintro Φ ⟨f, hf⟩
    let e : Fin n → ℝ := fun i => if i = (⟨1, by omega⟩ : Fin n) then (n : ℝ) else 0
    have havg0 : avg (0 : Fin n → ℝ) = 0 := by simp [avg]
    have havge : avg e = 1 := by
      unfold avg
      simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp
    have he0 : e ⟨0, by omega⟩ = 0 := by
      simp only [e]
      rw [if_neg]
      intro h
      have := congrArg Fin.val h
      simp at this
    set x0 : Fin n := ⟨0, by omega⟩ with hx0
    have h1 : Φ 0 x0 = f x0 0 := by rw [hf]; rfl
    have h2 : Φ e x0 = f x0 0 := by rw [hf, he0]
    by_cases hc : 1 / 2 ≤ |f x0 0|
    · refine ⟨0, fun i => by simp, x0, ?_⟩
      rw [h1, havg0, sub_zero]
      exact hc
    · refine ⟨e, fun i => ?_, x0, ?_⟩
      · simp only [e]
        split_ifs
        · rw [abs_of_pos hn0]
        · simp
      · rw [h2, havge]
        push Not at hc
        rw [abs_lt] at hc
        rw [abs_sub_comm, le_abs]
        left
        linarith
  · intro Φ hadd
    have h0 : Φ 0 = 0 := by
      have := hadd 0 0
      simp only [add_zero] at this
      have h := congrArg (fun w => w - Φ 0) this
      simp only [sub_self, add_sub_cancel_right] at h
      exact h.symm
    have hneg : Φ (fun _ => -1) = -Φ (fun _ => 1) := by
      have := hadd (fun _ => 1) (fun _ => -1)
      have e : ((fun _ => (1 : ℝ)) + fun _ => -1 : Fin n → ℝ) = 0 := by
        funext i; simp
      rw [e, h0] at this
      linear_combination -this
    intro x
    have hx := congrFun hneg x
    simp only [Pi.neg_apply] at hx
    rw [hx]
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := hlt
    norm_num at h1 h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  · intro u x
    simp [anoLayer]
