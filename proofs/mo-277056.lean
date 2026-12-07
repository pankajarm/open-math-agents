import OMAStatements.S_mo_277056
import Mathlib

namespace OMA.P_mo_277056

open OMA.S_mo_277056
open Filter
open scoped BigOperators Topology

noncomputable def fac {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (i : Fin n) (b : Bool) : ℝ :=
  (if i ∈ S then (if b then -1 else 1) else 1) * (if i = j then (if b then 1 else 0) else 1)

lemma char_eq {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    character S x = ∏ i ∈ S, (if x i then (-1 : ℝ) else 1) := by
  unfold character
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

lemma sum_eq_prod {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    ∑ x : Bits n, character S x * (if x j then (1 : ℝ) else 0) =
      ∏ i : Fin n, ∑ b : Bool, fac S j i b := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold fac
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_ite_eq', char_eq]
  simp

lemma prod_zero {n : ℕ} (S : Finset (Fin n)) (j i : Fin n) (hi : i ∈ S) (hij : i ≠ j) :
    ∏ i : Fin n, ∑ b : Bool, fac S j i b = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [fac, hi, hij]

lemma prod_single {n : ℕ} (j : Fin n) :
    ∏ i : Fin n, ∑ b : Bool, fac {j} j i b = -(2 : ℝ) ^ (n - 1) := by
  have : ∀ i : Fin n, ∑ b : Bool, fac {j} j i b = if i = j then -1 else 2 := by
    intro i
    by_cases h : i = j
    · subst h; simp [fac]
    · simp [fac, h]
  simp only [this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  rw [if_pos rfl]
  have h2 : ∏ x ∈ Finset.univ.erase j, (if x = j then (-1 : ℝ) else 2) =
      ∏ x ∈ Finset.univ.erase j, (2 : ℝ) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [if_neg (Finset.ne_of_mem_erase hx)]
  rw [h2, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin]
  ring

lemma meas_eq {n : ℕ} (S : Finset (Fin n)) :
    measurement S = (∑ j : Fin n, (2 : ℝ) ^ j.val * ∏ i : Fin n, ∑ b : Bool, fac S j i b) /
      ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  unfold measurement ramp
  congr 1
  simp_rw [← sum_eq_prod, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  unfold index
  push_cast
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

lemma part1 (n : ℕ) (i : Fin n) :
    measurement ({i} : Finset (Fin n)) = -(2 : ℝ) ^ i.val / (2 * ((2 : ℝ) ^ n - 1)) := by
  rw [meas_eq]
  have hsum : ∑ j : Fin n, (2 : ℝ) ^ j.val * ∏ k : Fin n, ∑ b : Bool, fac {i} j k b =
      (2 : ℝ) ^ i.val * (-(2 : ℝ) ^ (n - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), prod_single]
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    rw [prod_zero {i} j i (Finset.mem_singleton_self i) (Ne.symm (Finset.ne_of_mem_erase hj)),
      mul_zero]
  rw [hsum]
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hp : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  rw [hp]
  have : (2 : ℝ) * 2 ^ (n - 1) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
    linarith
  field_simp

lemma part2 (n : ℕ) (S : Finset (Fin n)) (hS : 2 ≤ S.card) : measurement S = 0 := by
  rw [meas_eq]
  rw [Finset.sum_eq_zero]
  · simp
  intro j _
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ S, i ≠ j := by
    by_contra h
    push Not at h
    have : S ⊆ {j} := fun i hi => Finset.mem_singleton.mpr (h i hi)
    have := Finset.card_le_card this
    simp at this
    omega
  rw [prod_zero S j i hi hij, mul_zero]

lemma meas_single_ne (n : ℕ) (i : Fin n) : measurement ({i} : Finset (Fin n)) ≠ 0 := by
  rw [part1]
  have hn : 1 ≤ n := by have := i.isLt; omega
  have : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h1 : (0 : ℝ) < 2 * (2 ^ n - 1) := by linarith
  have h2 : (0 : ℝ) < 2 ^ i.val := by positivity
  exact (div_neg_of_neg_of_pos (by linarith) h1).ne

lemma card_small (n : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ 1).card = 1 + n := by
  have : (Finset.univ.filter fun S : Finset (Fin n) => S.card ≤ 1) =
      Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  rw [this, Finset.card_union_of_disjoint]
  · simp [Finset.card_powersetCard]
  · rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega

lemma part3 (n : ℕ) (hn : 0 < n) : zeroFraction n = 1 - (n : ℝ) / ((2 : ℝ) ^ n - 1) := by
  classical
  unfold zeroFraction
  have hfilt : (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ measurement S = 0) =
      Finset.univ.filter fun S : Finset (Fin n) => ¬ S.card ≤ 1 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hm⟩ hc
      have h1 : S.card = 1 := by
        have := Finset.card_pos.mpr hne; omega
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact meas_single_ne n i hm
    · intro h
      refine ⟨Finset.card_pos.mp (by omega), part2 n S (by omega)⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun S : Finset (Fin n) => S.card ≤ 1)
  rw [card_small, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard
  have hc2 : (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty ∧ measurement S = 0).card =
      2 ^ n - (1 + n) := by
    rw [hfilt]
    omega
  rw [hc2]
  have hle : 1 + n ≤ 2 ^ n := by have := Nat.lt_two_pow_self (n := n); omega
  rw [Nat.cast_sub hle]
  push_cast
  have : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hne : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma part4 : Tendsto zeroFraction atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) / 2 ^ n) / (1 - (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 : Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 1) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_sub (1 : ℝ)
    have := h1.div h2 one_ne_zero
    rw [zero_div] at this
    exact this
  have h3 : Tendsto (fun n : ℕ => 1 - ((n : ℝ) / 2 ^ n) / (1 - (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) := by
    simpa using hlim.const_sub (1 : ℝ)
  apply h3.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [part3 n hn]
  congr 1
  have : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hne : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have hne2 : (1 : ℝ) - (1 / 2) ^ n ≠ 0 := by
    rw [div_pow, one_pow]
    have h22 := this
    have : 1 / (2 : ℝ) ^ n ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) h22
    linarith
  rw [div_pow, one_pow] at hne2 ⊢
  field_simp

end OMA.P_mo_277056

theorem OMA.solution : type_of% @OMA.S_mo_277056.main :=
  ⟨OMA.P_mo_277056.part1, OMA.P_mo_277056.part2, OMA.P_mo_277056.part3, OMA.P_mo_277056.part4⟩
