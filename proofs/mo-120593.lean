import OMAStatements.S_mo_120593
import Mathlib

theorem OMA.aux_two_digits_120593 (c N : ℕ) (hc : 2 ≤ c) (hcN : c ≤ N) (hN : N < c * c) :
    Nat.digits c N = [N % c, N / c] := by
  have hpos : 0 < N := by omega
  rw [Nat.digits_def' (by omega) hpos]
  have h1 : 1 ≤ N / c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2 : N / c < c := (Nat.div_lt_iff_lt_mul (by omega)).mpr hN
  rw [Nat.digits_of_lt c (N / c) (by omega) h2]

theorem OMA.aux_key_120593 (N d b : ℕ) (hb : 2 ≤ b) :
    ∃ c ∈ OMA.S_mo_120593.candidates N d,
      OMA.S_mo_120593.occurrences N d b ≤ OMA.S_mo_120593.occurrences N d c := by
  have h2 : 2 ∈ OMA.S_mo_120593.candidates N d := by
    simp [OMA.S_mo_120593.candidates]
  unfold OMA.S_mo_120593.occurrences
  by_cases hN0 : N = 0
  · exact ⟨2, h2, by simp [hN0]⟩
  simp only [hN0, if_false]
  by_cases hbs : b ≤ N.sqrt
  · refine ⟨b, ?_, le_rfl⟩
    simp [OMA.S_mo_120593.candidates, hb, hbs]
  push Not at hbs
  have hbb : N < b * b := by
    have h := Nat.sqrt_lt'.mp hbs
    rwa [sq] at h
  by_cases hNb : N < b
  · rw [Nat.digits_of_lt b N hN0 hNb]
    by_cases hd : N = d
    · refine ⟨N + 1, ?_, ?_⟩
      · simp [OMA.S_mo_120593.candidates]
        omega
      · rw [Nat.digits_of_lt (N + 1) N hN0 (by omega)]
    · exact ⟨2, h2, by simp [hd]⟩
  push Not at hNb
  rw [OMA.aux_two_digits_120593 b N hb hNb hbb]
  have hdiv := Nat.div_add_mod N b
  have hmodlt := Nat.mod_lt N (show b > 0 by omega)
  have hq1 : 1 ≤ N / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hr : N % b = d <;> by_cases hq : N / b = d
  · refine ⟨b, ?_, ?_⟩
    swap
    · rw [OMA.aux_two_digits_120593 b N hb hNb hbb]
    have hNd : N = d * (b + 1) := by rw [← hq]; nth_rewrite 1 [← hdiv]; rw [hr, ← hq]; ring
    have hdpos : 0 < d := by omega
    have : N / d = b + 1 := by rw [hNd, Nat.mul_div_cancel_left _ hdpos]
    simp [OMA.S_mo_120593.candidates]
    omega
  · -- only the last digit matches: use base N - d
    set c := N - d with hcdef
    have hcb : c = b * (N / b) := by omega
    have hbc : b ≤ c := by rw [hcb]; nlinarith
    have hNc : N = c + d := by omega
    have hcN : c ≤ N := by omega
    have hdc : d < c := by omega
    have hNcc : N < c * c := by nlinarith
    refine ⟨c, ?_, ?_⟩
    · simp [OMA.S_mo_120593.candidates]
      omega
    · rw [OMA.aux_two_digits_120593 c N (by omega) hcN hNcc]
      have hm : N % c = d := by
        rw [hNc, Nat.add_mod_left, Nat.mod_eq_of_lt hdc]
      simp [List.count_cons, hm, hr, hq]
  · -- only the leading digit matches: use base N / d
    have hdpos : 0 < d := by omega
    set c := N / d with hcdef
    have hbc : b ≤ c := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [← hq]; exact Nat.div_mul_le_self N b |>.trans' (by rw [Nat.mul_comm]))
    have hcN : c ≤ N := Nat.div_le_self N d
    have hNcc : N < c * c := lt_of_lt_of_le hbb (Nat.mul_le_mul hbc hbc)
    have hqc : N / c = d := by
      apply le_antisymm
      · rw [← hq]; exact Nat.div_le_div_left hbc (by omega)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.mul_div_le N d)
    refine ⟨c, ?_, ?_⟩
    · simp [OMA.S_mo_120593.candidates]
      omega
    · rw [OMA.aux_two_digits_120593 c N (by omega) hcN hNcc]
      simp [List.count_cons, hqc, hr, hq]
  · exact ⟨2, h2, by simp [hr, hq]⟩

theorem OMA.solution : type_of% @OMA.S_mo_120593.main := by
  intro N d
  have h2 : 2 ∈ OMA.S_mo_120593.candidates N d := by
    simp [OMA.S_mo_120593.candidates]
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (OMA.S_mo_120593.candidates N d)
    (fun b => OMA.S_mo_120593.occurrences N d b) ⟨2, h2⟩
  have hm2 : 2 ≤ m := by
    simp only [OMA.S_mo_120593.candidates, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_filter] at hm
    omega
  refine ⟨m, hm, hm2, fun b hb => ?_⟩
  obtain ⟨c, hc, hle⟩ := OMA.aux_key_120593 N d b hb
  exact hle.trans (hmax c hc)
