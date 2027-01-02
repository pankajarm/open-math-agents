import OMAStatements.S_mo_383157_c2
import Mathlib

namespace OMA.S_mo_383157_c2
namespace P3
lemma D_s (a m : ℤ) (c : ℂ) : D a (Finsupp.single m c) = Finsupp.single (m + a) (-(c * ((m : ℂ) + 1 / 2 + (a : ℂ) / 2))) := by
  rw [D, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_neg]
lemma P_s (m : ℤ) (c : ℂ) : P (Finsupp.single m c) = if 0 ≤ m then Finsupp.single m c else 0 := by
  simp only [P, Finsupp.linearCombination_single]; split_ifs <;> simp

lemma witt (a b : ℤ) : D a ∘ₗ D b - D b ∘ₗ D a = ((a : ℂ) - b) • D (a + b) := by
  apply Finsupp.lhom_ext
  intro m c
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, D_s, Finsupp.smul_single, smul_eq_mul]
  rw [show m + b + a = m + (a + b) by ring, show m + a + b = m + (a + b) by ring, ← Finsupp.single_sub]
  congr 1
  push_cast; ring

lemma diag_eq (a b m : ℤ) : diag a b m = if a + b = 0 then
    (if 0 ≤ m ∧ m < a then ((m : ℂ) + 1 / 2 - a / 2) ^ 2 else if a ≤ m ∧ m < 0 then -((m : ℂ) + 1 / 2 - a / 2) ^ 2 else 0) else 0 := by
  unfold diag
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, D_s, P_s, Finsupp.sub_apply]
  by_cases h : a + b = 0
  · obtain rfl : b = -a := by omega
    have e1 : m + -a + a = m := by ring
    rw [if_pos h, e1]
    by_cases h1 : 0 ≤ m <;> by_cases h2 : 0 ≤ m + -a
    · rw [if_pos h1, if_pos h2, if_neg (by omega), if_neg (by omega), D_s, e1, sub_self]
    · rw [if_pos h1, if_neg h2, if_pos (by omega), map_zero]
      simp only [Finsupp.single_eq_same, Finsupp.zero_apply]; push_cast; ring
    · rw [if_neg h1, if_pos h2, if_neg (by omega), if_pos (by omega), D_s, e1]
      simp only [Finsupp.single_eq_same, Finsupp.zero_apply]; push_cast; ring
    · rw [if_neg h1, if_neg h2, if_neg (by omega), if_neg (by omega), map_zero, sub_self]
  · rw [if_neg h]
    have e1 : m + b + a ≠ m := by omega
    split_ifs <;> simp [D_s, e1]

lemma supp (a b : ℤ) : Function.support (diag a b) ⊆ ↑(Finset.Ico (-|a|) |a|) := by
  intro m hm
  rw [Function.mem_support, diag_eq] at hm
  rw [Finset.coe_Ico, Set.mem_Ico]
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  have h3 := abs_nonneg a
  split_ifs at hm with h h' h''
  · constructor <;> omega
  · constructor
    · omega
    · omega
  · exact absurd rfl hm
  · exact absurd rfl hm

lemma sq_sum (n : ℕ) : ∑ k ∈ Finset.range n, ((k : ℂ) + 1 / 2 - n / 2) ^ 2 = ((n : ℂ) ^ 3 - n) / 12 := by
  have h : ∀ (c : ℂ) (N : ℕ), ∑ k ∈ Finset.range N, ((k : ℂ) + c) ^ 2 =
      (N : ℂ) * (N - 1) * (2 * N - 1) / 6 + c * N * (N - 1) + N * c ^ 2 := by
    intro c N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have := h (1 / 2 - n / 2) n
  simp only [← add_sub_assoc] at this
  rw [this]; ring

lemma coc_pos (n : ℕ) : cocycle n (-n) = ((n : ℂ) ^ 3 - n) / 12 := by
  have hs : Function.support (diag n (-n)) ⊆ ↑((Finset.range n).image (fun k : ℕ => (k : ℤ))) := by
    intro m hm
    rw [Function.mem_support, diag_eq] at hm
    rw [Finset.mem_coe, Finset.mem_image]
    split_ifs at hm with h h' h''
    · exact ⟨m.toNat, Finset.mem_range.2 (by omega), by omega⟩
    · omega
    · exact absurd rfl hm
    · exact absurd rfl hm
  rw [cocycle, finsum_eq_sum_of_support_subset _ hs, Finset.sum_image (by intro a _ b _ h; simpa using h), ← sq_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [diag_eq, if_pos (by omega), if_pos (by omega)]; push_cast; ring

lemma coc_neg (n : ℕ) : cocycle (-n) n = -(((n : ℂ) ^ 3 - n) / 12) := by
  have hs : Function.support (diag (-n) n) ⊆ ↑((Finset.range n).image (fun k : ℕ => (k : ℤ) - n)) := by
    intro m hm
    rw [Function.mem_support, diag_eq] at hm
    rw [Finset.mem_coe, Finset.mem_image]
    split_ifs at hm with h h' h''
    · omega
    · exact ⟨(m + n).toNat, Finset.mem_range.2 (by omega), by omega⟩
    · exact absurd rfl hm
    · exact absurd rfl hm
  rw [cocycle, finsum_eq_sum_of_support_subset _ hs, Finset.sum_image (by intro a _ b _ h; simpa using h), ← sq_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.1 hk
  rw [diag_eq, if_pos (by omega), if_neg (by omega), if_pos (by omega)]; push_cast; ring

lemma coc (a b : ℤ) : cocycle a b = if a + b = 0 then ((a : ℂ) ^ 3 - a) / 12 else 0 := by
  split_ifs with h
  · obtain rfl : b = -a := by omega
    obtain ⟨n, rfl | rfl⟩ := a.eq_nat_or_neg
    · rw [coc_pos]; push_cast; ring
    · rw [neg_neg, coc_neg]; push_cast; ring
  · have : diag a b = fun _ => 0 := by funext m; rw [diag_eq, if_neg h]
    rw [cocycle, this, finsum_zero]

lemma diag_rho (n : ℕ) (j : Fin n) : diag n (-n) (n - 1 - (j : ℕ)) = rho n j ^ 2 := by
  have := j.isLt
  rw [diag_eq, if_pos (by omega), if_pos (by omega), rho]; push_cast; ring

lemma rho_sq (n : ℕ) : ∑ j, rho n j ^ 2 = ((n : ℂ) ^ 3 - n) / 12 := by
  rw [← sq_sum, ← Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℂ) + 1 / 2 - n / 2) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rho]; ring

lemma pd_pow {n : ℕ} (α : Fin n → ℂ) (c : ℂ) (j : Fin n) (H : Fin n → ℝ) :
    pd j (fun H => c * power α H) H = (rho n j + α j) * (c * power α H) := by
  unfold pd power
  have h1 : ∀ s : ℝ, ∑ i, (rho n i + α i) * ((Function.update H j s i : ℝ) : ℂ) =
      (rho n j + α j) * (s : ℂ) + ∑ i ∈ Finset.univ.erase j, (rho n i + α i) * (H i : ℂ) := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [h1]
  have h2 : ∑ i, (rho n i + α i) * (H i : ℂ) =
      (rho n j + α j) * (H j : ℂ) + ∑ i ∈ Finset.univ.erase j, (rho n i + α i) * (H i : ℂ) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  rw [h2]
  have h3 : HasDerivAt (fun s : ℝ => (rho n j + α j) * (s : ℂ) + ∑ i ∈ Finset.univ.erase j, (rho n i + α i) * (H i : ℂ))
      ((rho n j + α j) * 1) (H j) := ((Complex.ofRealCLM.hasDerivAt (x := H j)).const_mul _).add_const _
  rw [(h3.cexp.const_mul c).deriv]; ring

lemma lap_power {n : ℕ} (α : Fin n → ℂ) (H : Fin n → ℝ) :
    lap (power α) H = (((n : ℂ) ^ 3 - n) / 24 - (∑ j, α j ^ 2) / 2) * power α H := by
  have h1 : ∀ j, pd j (power α) = fun H => (rho n j + α j) * power α H := by
    intro j; funext H
    have := pd_pow α 1 j H
    simpa using this
  unfold lap
  simp only [h1, pd_pow]
  have h2 : ((n : ℂ) ^ 3 - n) / 24 = (∑ j, rho n j ^ 2) / 2 := by rw [rho_sq]; ring
  rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end P3
end OMA.S_mo_383157_c2

open OMA.S_mo_383157_c2

theorem OMA.solution : type_of% @OMA.S_mo_383157_c2.main := by
  refine ⟨P3.witt, fun a b => ⟨(Finset.finite_toSet _).subset (P3.supp a b), P3.coc a b⟩, fun n => ⟨P3.diag_rho n, ?_, ?_⟩, ?_⟩
  · intro m hm
    rw [P3.diag_eq] at hm
    split_ifs at hm with h h' h''
    · exact ⟨⟨(n - 1 - m).toNat, by omega⟩, by simp only; omega⟩
    · omega
    · exact absurd rfl hm
    · exact absurd rfl hm
  · rw [P3.coc_pos, P3.rho_sq]
  · intro n α H _
    refine ⟨P3.lap_power α H, ?_⟩
    rw [P3.lap_power, P3.coc_pos]; ring
