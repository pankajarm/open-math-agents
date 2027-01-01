import OMAStatements.S_mo_184898_c2
import Mathlib

namespace W184898

open OMA.S_mo_184898_c2

lemma root_bound {d : ℕ} (c : Fin (d + 1) → ℤ) (hc : ∃ i, c i ≠ 0) (x : ℤ) (hx0 : x ≠ 0)
    (hx : evalCoeffs c x = 0) : |x| ≤ ∑ i, |c i| := by
  classical
  set S := Finset.univ.filter (fun i => c i ≠ 0) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hc; exact ⟨i, by simp [hS, hi]⟩
  set j := S.min' hne
  have hj : c j ≠ 0 := by
    have := S.min'_mem hne
    simpa [hS] using this
  have hlow : ∀ i, i < j → c i = 0 := by
    intro i hi
    by_contra h
    have : j ≤ i := S.min'_le i (by simp [hS, h])
    exact absurd hi (not_lt.2 this)
  have hdiv : ∀ i ∈ Finset.univ.erase j, x ^ ((j : ℕ) + 1) ∣ c i * x ^ (i : ℕ) := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hlow i h, zero_mul]; exact dvd_zero _
    · exact Dvd.dvd.mul_left (pow_dvd_pow x (by exact_mod_cast h)) _
  have hsum : x ^ ((j : ℕ) + 1) ∣ ∑ i ∈ Finset.univ.erase j, c i * x ^ (i : ℕ) :=
    Finset.dvd_sum hdiv
  have htot : c j * x ^ (j : ℕ) + ∑ i ∈ Finset.univ.erase j, c i * x ^ (i : ℕ) = 0 := by
    rw [Finset.add_sum_erase _ (fun i => c i * x ^ (i : ℕ)) (Finset.mem_univ j)]; exact hx
  have h1 : x ^ ((j : ℕ) + 1) ∣ c j * x ^ (j : ℕ) := by
    have : c j * x ^ (j : ℕ) = -(∑ i ∈ Finset.univ.erase j, c i * x ^ (i : ℕ)) := by linarith
    rw [this]; exact (dvd_neg).2 hsum
  have h2 : x ∣ c j := by
    rw [pow_succ, mul_comm (c j)] at h1
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hx0)).1 h1
  have h3 : |x| ≤ |c j| := by
    have := Int.natAbs_le_of_dvd_ne_zero h2 hj
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast this
  exact h3.trans (Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _)
    (Finset.mem_univ j))

lemma test_iff {d : ℕ} (c : Fin (d + 1) → ℤ) : test c = true ↔ ∃ x : ℤ, evalCoeffs c x = 0 := by
  have hB : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have key : test c = true ↔ ∃ x ∈ Finset.Icc (-(∑ i, |c i|)) (∑ i, |c i|), evalCoeffs c x = 0 := by
    unfold test
    rw [List.any_eq_true]
    constructor
    · rintro ⟨n, hn, h⟩
      rw [List.mem_range] at hn
      refine ⟨(n : ℤ) - ∑ i, |c i|, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by simpa using h⟩
    · rintro ⟨x, hx, h⟩
      rw [Finset.mem_Icc] at hx
      refine ⟨(x + ∑ i, |c i|).toNat, List.mem_range.2 (by omega), ?_⟩
      rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]; simpa using h
  rw [key]
  constructor
  · rintro ⟨x, -, hx⟩; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    by_cases h : x = 0 ∨ ∀ i, c i = 0
    · refine ⟨0, Finset.mem_Icc.2 ⟨by linarith, hB⟩, ?_⟩
      rcases h with h | h
      · subst h; exact hx
      · simp [evalCoeffs, h]
    push Not at h
    obtain ⟨hx0, hc⟩ := h
    have := root_bound c hc x hx0 hx
    exact ⟨x, Finset.mem_Icc.2 (abs_le.1 this), hx⟩

end W184898

open W184898 OMA.S_mo_184898_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_184898_c2.main := by
  refine ⟨fun d c => test_iff c, fun d C => ?_, fun d C => ?_⟩
  · classical
    unfold failures
    convert Finset.card_empty (α := Fin (d + 1) → ℤ)
    rw [Finset.filter_eq_empty_iff]
    intro c _ h
    exact h (test_iff c)
  · rw [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
