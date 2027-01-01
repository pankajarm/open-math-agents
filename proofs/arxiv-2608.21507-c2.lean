import OMAStatements.S_arxiv_2608_21507_c2
import Mathlib

open Finset

open OMA.S_arxiv_2608_21507_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21507_c2.main := by
  intro d
  have hcard : ∀ k : ℕ, (conePts d k).card = (d + k).choose d := by
    intro k
    rw [conePts, Finset.card_finsuppAntidiag_nat_eq_choose]
    have h := Nat.choose_symm (n := d + k) (k := k) (Nat.le_add_left k d)
    simp only [Nat.add_sub_cancel] at h
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [show d + 1 + k - 1 = d + k by omega, ← h]
  refine ⟨hcard, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      intro y hy
      refine ⟨Fin.elim0, fun t => t.elim0, ?_⟩
      have hs : (univ : Finset (Fin (d + 1))).sum y = 0 :=
        (Finset.mem_finsuppAntidiag.1 hy).1
      have hy0 : y = 0 := by
        ext i
        have := Finset.sum_eq_zero_iff.1 hs i (mem_univ i)
        simpa using this
      simp [hy0]
    | succ k ih =>
      intro y hy
      have hsum : (univ : Finset (Fin (d + 1))).sum y = k + 1 :=
        (Finset.mem_finsuppAntidiag.1 hy).1
      have hne : ∃ i, y i ≠ 0 := by
        by_contra hc
        push_neg at hc
        rw [Finset.sum_congr rfl (fun i _ => hc i)] at hsum
        simp at hsum
      obtain ⟨i, hi⟩ := hne
      have hle : Finsupp.single i 1 ≤ y := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
      set y' : Fin (d + 1) →₀ ℕ := y - Finsupp.single i 1 with hy'def
      have hsplit : y' + Finsupp.single i 1 = y := tsub_add_cancel_of_le hle
      have hone : ∑ x : Fin (d + 1), (Finsupp.single i (1 : ℕ)) x = 1 := by
        simp
      have hsum' : ∑ x : Fin (d + 1), y' x = k := by
        have h2 : ∑ x : Fin (d + 1), (y' + Finsupp.single i 1 : Fin (d + 1) →₀ ℕ) x = k + 1 := by
          rw [hsplit]; exact hsum
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hone] at h2
        omega
      have hy'mem : y' ∈ conePts d k := by
        rw [conePts, Finset.mem_finsuppAntidiag]
        exact ⟨hsum', by simp⟩
      obtain ⟨v, hv1, hv2⟩ := ih y' hy'mem
      refine ⟨Fin.cons (Finsupp.single i 1) v, ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ ?_ t
        · rw [conePts, Finset.mem_finsuppAntidiag]
          exact ⟨by simpa using hone, by simp⟩
        · intro j
          simpa using hv1 j
      · rw [Fin.sum_cons, ← hv2, ← hsplit]
        exact add_comm _ _
  · have hfun : (fun n => ((conePts d n).card : ℚ)) = (fun n => (((d + n).choose d : ℕ) : ℚ)) := by
      funext n
      rw [hcard n]
    rw [hfun]
    exact PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := ℚ) (d := d)
