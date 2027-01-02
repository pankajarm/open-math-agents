import OMAStatements.S_arxiv_2610_01216_c2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2610_01216_c2
noncomputable section
variable {N : ℕ} {K : Shape N} {d : ℝ} {i j : Fin N}

private def gap (K : Shape N) (i j k : Fin N) :=
  if k = i ∨ k = j then (0:ℝ) else K i k - K j k

private def defect (K : Shape N) (i j : Fin N) :=
  (∑ k, gap K i j k ^ 2) - (∑ k, gap K i j k)^2 / (N:ℝ)

private lemma defectNonneg (K : Shape N) (i j : Fin N) : 0 ≤ defect K i j := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  apply sub_nonneg.mpr
  rw [div_le_iff₀ hn,mul_comm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1:ℝ)) (gap K i j)
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,
    Fintype.card_fin] using h

private lemma identity (h : criterion K d) (hij : i ≠ j) :
    (K i j + 2 - 8*d^2)*(K i j - 1)^2 = 4*d^2*defect K i j := by
  obtain ⟨_,symm,diag,_,gram⟩ := h
  have hd (k) : K i k - K j k = gap K i j k +
      (if k = i then 1-K i j else 0) + (if k = j then K i j - 1 else 0) := by
    by_cases hi : k = i
    · subst k
      simp [gap,hij,diag,symm j i]
    by_cases hj : k = j
    · subst k
      simp [gap,Ne.symm hij,diag]
    simp [gap,hi,hj]
  have hq (k) : K i k * K i k + K j k * K j k - 2*(K i k*K j k) =
      gap K i j k ^ 2 + (if k = i then (K i j-1)^2 else 0) +
      (if k = j then (K i j-1)^2 else 0) := by
    by_cases hi : k = i
    · subst k
      simp [gap,hij,diag,symm j i]
      ring
    by_cases hj : k = j
    · subst k
      simp [gap,Ne.symm hij,diag]
      ring
    simp [gap,hi,hj]
    ring
  have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => hd k)
  have q := Finset.sum_congr (s₁:=Finset.univ) rfl (fun k _ => hq k)
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum] at s q
  have eq : (∑ k, gap K i j k) = (∑ k, K i k) - ∑ k, K j k := by linarith
  have e₁ := gram i i
  have e₂ := gram j j
  rw [diag] at e₁ e₂
  unfold defect
  rw [eq]
  linear_combination e₁ + e₂ - 2 * gram i j + 4*d^2*q

private lemma compareRows (h : criterion K d) {k m : Fin N}
    (hij : i ≠ j) (hkm : k ≠ m) (hr : K k m ≤ K i j) :
    (K i j - K k m)*(K i j - 1)^2 ≤ 4*d^2*(defect K i j - defect K k m) := by
  have h₁ := identity h hij
  have h₂ := identity h hkm
  have lo := (h.2.2.2.1 k m hkm).1
  have hp : 0 < (K k m - 1)^2 := pow_pos (sub_pos.mpr lo) _
  have hc : 0 ≤ K k m + 2 - 8*d^2 := by
    apply nonneg_of_mul_nonneg_left _ hp
    rw [h₂]
    exact mul_nonneg (by positivity) (defectNonneg _ _ _)
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr lo.le) (sub_le_sub hr (le_refl 1)) 2
  linarith [mul_le_mul_of_nonneg_left hsq hc]

private lemma spread {i j k m : Fin N} {p r : ℝ} (h : criterion K d)
    (bound : ∀ a b, a ≠ b → r ≤ K a b ∧ K a b ≤ p)
    (hij : i ≠ j) (hkm : k ≠ m) (hx : K i j = p) (hy : K k m = r) (hl : r < p) :
    (p-1)^2 ≤ 2*N*(p-r) := by
  have h₁ := compareRows h hij hkm (by rw [hx,hy]; exact hl.le)
  rw [hx,hy] at h₁
  have hd : defect K i j ≤ N * (p-r)^2 := by
    apply le_trans (sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
    have hp (z : Fin N) (_ : z ∈ Finset.univ) : gap K i j z ^ 2 ≤ (p-r)^2 := by
      unfold gap
      split
      · simp [sq_nonneg]
      · rename_i hz
        have hz₁ := bound i z (Ne.symm (not_or.mp hz).1)
        have hz₂ := bound j z (Ne.symm (not_or.mp hz).2)
        have ha : |K i z-K j z| ≤ p-r := abs_le.mpr ⟨by linarith,by linarith⟩
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    simpa using Finset.sum_le_sum hp
  have hc : 4*d^2 ≤ 2 := by
    have h₂ := identity h hkm
    have hh := h.2.2.2.1 k m hkm
    have hp : 0 < (K k m - 1)^2 := pow_pos (sub_pos.mpr hh.1) _
    have hb : 0 ≤ K k m + 2 - 8*d^2 := by
      apply nonneg_of_mul_nonneg_left _ hp
      rw [h₂]
      exact mul_nonneg (by positivity) (defectNonneg _ _ _)
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  refine le_trans h₁ ?_
  calc
    _ ≤ 4*d^2*(N*(p-r)^2) := mul_le_mul_of_nonneg_left
      ((sub_le_self _ (defectNonneg _ _ _)).trans hd) (by positivity)
    _ ≤ 2*(N*(p-r)^2) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01216_c2.main := by
  constructor
  · rintro N K d p r h hb ⟨i,j,hij,hp⟩ ⟨k,m,hkm,hr⟩
    by_cases hlt : r < p
    · exact Or.inr (spread h hb hij hkm hp hr hlt)
    left
    intro a b hab
    refine ⟨hab, ?_⟩
    intro c hca hcb
    linarith [hb a c (Ne.symm hca),hb b c (Ne.symm hcb)]
  · intro p r d h
    have eq : defect (cyclic p r) 0 1 = defect (cyclic p r) 0 2 := by
      simp [defect,gap,cyclic,Fin.sum_univ_succ]
    have hn : (0:Fin 5) ≠ 1 := by decide
    have hm : (0:Fin 5) ≠ 2 := by decide
    have he : p = r := by
      rcases lt_trichotomy p r with hp | hp | hp
      · have hi := compareRows h hm hn hp.le
        rw [← eq,sub_self,mul_zero] at hi
        have hr : 1 < r := (h.2.2.2.1 _ _ hm).1
        exact False.elim ((not_lt_of_ge hi) (mul_pos (sub_pos.mpr hp) (pow_pos (sub_pos.mpr hr) 2)))
      · exact hp
      · have hi := compareRows h hn hm hp.le
        rw [eq,sub_self,mul_zero] at hi
        have hr : 1 < p := (h.2.2.2.1 _ _ hn).1
        exact False.elim ((not_lt_of_ge hi) (mul_pos (sub_pos.mpr hp) (pow_pos (sub_pos.mpr hr) 2)))
    subst r
    refine ⟨rfl,⟨hn,?_⟩,⟨by decide,?_⟩⟩ <;> intro k hk hj <;> fin_cases k <;>
      first | rfl | exact False.elim (hk rfl) | exact False.elim (hj rfl)

end
