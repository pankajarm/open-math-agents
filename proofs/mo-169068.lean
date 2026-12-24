import OMAStatements.S_mo_169068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_169068.main := by
  intro X P hP f hf
  obtain ⟨h1, hmono, havg⟩ := hP
  have idem : ∀ g, P (P g) = P g := by
    intro g
    have := havg 1 g
    rw [one_mul, h1, one_mul] at this
    exact this
  have hPf : 0 ≤ P f := by
    have := hmono hf
    rwa [map_zero] at this
  constructor
  · intro t ht0 ht1 g
    have h : (1 - t) ≠ 0 := by linarith
    constructor
    · intro hg
      have hPg : P g = P f + t • P g := by
        have := congrArg P hg
        rwa [map_add, map_smul, idem] at this
      have key : t • P g = (t / (1 - t)) • P f := by
        funext x
        have := congrFun hPg x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [div_mul_eq_mul_div, eq_div_iff h]
        linear_combination t * this
      rw [← key]; exact hg
    · intro hg
      have hPg : P g = P f + (t / (1 - t)) • P f := by
        have := congrArg P hg
        rwa [map_add, map_smul, idem] at this
      have key : t • P g = (t / (1 - t)) • P f := by
        rw [hPg]
        funext x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [key]; exact hg
  · constructor
    · rintro ⟨B, hB⟩
      funext x
      have h0 : 0 ≤ P f x := hPf x
      by_contra hne
      have hpos : 0 < P f x := lt_of_le_of_ne h0 (Ne.symm hne)
      have hfx : 0 ≤ f x := hf x
      set M := |B x| + 1 with hM
      have hMpos : 0 < M := by positivity
      set s := M / P f x with hs
      have hspos : 0 < s := div_pos hMpos hpos
      have ht1 : s / (1 + s) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have := hB (s / (1 + s)) (by positivity) ht1 x
      have e : s / (1 + s) / (1 - s / (1 + s)) = s := by
        have : (1 + s) ≠ 0 := by positivity
        field_simp
        ring
      rw [e] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      have e2 : s * P f x = M := div_mul_cancel₀ _ hpos.ne'
      have := le_abs_self (B x)
      linarith
    · intro h
      refine ⟨f, fun t _ _ => ?_⟩
      rw [h, smul_zero, add_zero]
