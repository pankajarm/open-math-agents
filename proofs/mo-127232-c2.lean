import OMAStatements.S_mo_127232_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_127232_c2

theorem OMA.solution : type_of% @OMA.S_mo_127232_c2.main := by
  intro n hn X N P T E pos tan inv hp cmp spec packet r t hr
  have gain (f : X) (k : ℕ) (l : ℝ) (hl : 0 < l) :
      (1+2*r*freq n k l) * P (T r t f) k l ≤ P f k l := by
    rw [spec r t hr, if_pos hl, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right (tan (2*r*freq n k l))
      (pos (-(2*r*freq n k l))).le
    rw [inv] at h
    exact mul_le_of_le_one_left (hp f k l) h
  have contr (f : X) : N (T r t f) ≤ N f := by
    have h := cmp (T r t f) f 1 1 zero_le_one zero_le_one
    simp only [one_mul] at h
    apply h
    intro k l
    by_cases hl : 0 < l
    · have hs : 0 ≤ 2*r*freq n k l := by unfold freq; positivity
      have h := mul_nonneg hs (hp (T r t f) k l)
      linarith [gain f k l hl]
    · rw [spec r t hr, if_neg hl]
      exact hp f k l
  refine ⟨contr,?_,gain⟩
  intro c hc
  let a := (1+max c 0)/2
  have ha : 0 < a := by unfold a; linarith [le_max_right c 0]
  have la : c < a := by unfold a; linarith [le_max_left c 0]
  have ua : a < 1 := by
    have h : max c 0 < 1 := max_lt_iff.mpr ⟨hc,zero_lt_one⟩
    unfold a
    linarith
  have hd : 0 < (1-a)/(2*r) := div_pos (sub_pos.mpr ua) (by positivity)
  obtain ⟨f,hf,supp⟩ := packet _ hd
  refine ⟨f,(mul_lt_mul_of_pos_right la hf).trans_le ?_⟩
  have h := cmp f (T r t f) a 1 ha.le zero_le_one
  simp only [one_mul] at h
  apply h
  intro k l
  by_cases h0 : P f k l = 0
  · rw [h0,mul_zero]
    exact hp _ _ _
  obtain ⟨hl,hw⟩ := supp k l h0
  have hsmall := (le_div_iff₀ (by positivity : 0 < 2*r)).mp hw
  rw [spec r t hr, if_pos hl]
  apply mul_le_mul_of_nonneg_right _ (hp f k l)
  exact le_trans (by linarith) (tan (-(2*r*freq n k l)))
