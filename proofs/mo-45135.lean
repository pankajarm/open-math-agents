import OMAStatements.S_mo_45135
import Mathlib

namespace W290
open Polynomial

lemma right (P : ℝ[X]) (h0 : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) (M : ℝ) :
    ∃ y, 0 < y ∧ M < P.eval y := by
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg P
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt h0)]; exact_mod_cast h0)
    hl.le
  exact ((Filter.eventually_gt_atTop 0).and (ht.eventually_gt_atTop M)).exists

lemma compneg (P : ℝ[X]) :
    (P.comp (-X)).natDegree = P.natDegree ∧
    (P.comp (-X)).leadingCoeff = P.leadingCoeff * (-1) ^ P.natDegree := by
  have h1 : (-X : ℝ[X]).natDegree = 1 := by rw [natDegree_neg, natDegree_X]
  refine ⟨by rw [natDegree_comp, h1, mul_one], ?_⟩
  rw [leadingCoeff_comp (by rw [h1]; norm_num), leadingCoeff_neg, leadingCoeff_X]

lemma left (P : ℝ[X]) (h0 : 0 < P.natDegree) (hl : 0 < P.leadingCoeff * (-1) ^ P.natDegree)
    (M : ℝ) : ∃ y, y < 0 ∧ M < P.eval y := by
  obtain ⟨h1, h2⟩ := compneg P
  obtain ⟨z, hz, hM⟩ := right (P.comp (-X)) (by rw [h1]; exact h0) (by rw [h2]; exact hl) M
  refine ⟨-z, by linarith, ?_⟩
  simpa using hM

lemma odd_root_pos (P : ℝ[X]) (hn : Odd P.natDegree) (hl : 0 < P.leadingCoeff) :
    ∃ x, P.eval x = 0 := by
  have h0 : 0 < P.natDegree := hn.pos
  obtain ⟨b, -, hb⟩ := right P h0 hl 0
  obtain ⟨a, -, ha⟩ := left (-P) (by rw [natDegree_neg]; exact h0)
    (by rw [natDegree_neg, leadingCoeff_neg, hn.neg_one_pow]; linarith) 0
  have hmem : (0 : ℝ) ∈ Set.Icc (P.eval a) (P.eval b) := by
    simp only [eval_neg] at ha
    exact ⟨by linarith, hb.le⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ a b P.continuous hmem
  exact ⟨x, hx⟩

lemma odd_root (P : ℝ[X]) (hn : Odd P.natDegree) : ∃ x, P.eval x = 0 := by
  have hP : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hn.pos
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hP) with h | h
  · obtain ⟨x, hx⟩ := odd_root_pos (-P) (by rw [natDegree_neg]; exact hn)
      (by rw [leadingCoeff_neg]; linarith)
    exact ⟨x, by simpa using hx⟩
  · exact odd_root_pos P hn h

lemma even_noninj_pos (P : ℝ[X]) (hn : Even P.natDegree) (h0 : 0 < P.natDegree)
    (hl : 0 < P.leadingCoeff) : ¬ Function.Injective (fun x => P.eval x) := by
  intro hinj
  obtain ⟨b, hb0, hb⟩ := right P h0 hl (P.eval 0)
  obtain ⟨a, ha0, ha⟩ := left P h0 (by rw [hn.neg_one_pow, mul_one]; exact hl) (P.eval 0)
  set c := min (P.eval a) (P.eval b)
  have hc1 : P.eval 0 < c := lt_min ha hb
  obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc' ha0.le P.continuous.continuousOn
    (show c ∈ Set.Icc (P.eval 0) (P.eval a) from ⟨hc1.le, min_le_left _ _⟩)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hb0.le P.continuous.continuousOn
    (show c ∈ Set.Icc (P.eval 0) (P.eval b) from ⟨hc1.le, min_le_right _ _⟩)
  simp only at hsc htc
  have hst : s = t := hinj (show P.eval s = P.eval t by rw [hsc, htc])
  have hs0 : s = 0 := by linarith [hs.2, ht.1]
  rw [hs0] at hsc
  linarith

lemma even_noninj (P : ℝ[X]) (hn : Even P.natDegree) (h0 : 0 < P.natDegree) :
    ¬ Function.Injective (fun x => P.eval x) := by
  have hP : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt h0
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hP) with h | h
  · intro hinj
    refine even_noninj_pos (-P) (by rw [natDegree_neg]; exact hn) (by rw [natDegree_neg]; exact h0)
      (by rw [leadingCoeff_neg]; linarith) ?_
    intro x y hxy
    exact hinj (by simpa using hxy)
  · exact even_noninj_pos P hn h0 h

end W290

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_45135.main := by
  rintro ⟨F, p, hdeg, hF, hfix⟩
  rcases Nat.even_or_odd p.natDegree with he | ho
  · apply W290.even_noninj p he (by omega)
    intro x y hxy
    have h1 : F (1 + F.symm x) = F (1 + F.symm y) := by
      have := hxy; simp only at this; rwa [hF x, hF y] at this
    have h2 := F.injective h1
    have h3 : F.symm x = F.symm y := by linarith
    exact F.symm.injective h3
  · have hq : (p - X).natDegree = p.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X]; omega)
    obtain ⟨x, hx⟩ := W290.odd_root (p - X) (by rw [hq]; exact ho)
    apply hfix x
    simp only [eval_sub, eval_X] at hx
    linarith
