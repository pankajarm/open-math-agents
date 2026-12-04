import OMAStatements.S_arxiv_1912_07481
import Mathlib

namespace OMA.W205.Z

open Matrix OMA.S_arxiv_1912_07481

noncomputable def W {n : ℕ} (w : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then w ⟨m, h⟩ else 0

lemma sum_ind {n : ℕ} (w : Fin n → ℝ) (c : ℕ) :
    ∑ j : Fin n, (if j.val = c then (1:ℝ) else 0) * w j = W w c := by
  unfold W
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ c := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : j.val ≠ c := by omega
    simp [this]

lemma Amul {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    (A n *ᵥ w) i = W w (n - 1 - i.val) - W w (n - i.val) := by
  rw [← sum_ind, ← sum_ind, ← Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul]
  congr 1
  have hi := i.isLt
  have hj := j.isLt
  simp only [A]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma Asymm (n : ℕ) : (A n)ᵀ = A n := by
  ext i j
  simp only [transpose_apply, A]
  split_ifs <;> first | rfl | (exfalso; omega)

lemma dself_nonneg {n : ℕ} (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))

lemma quad (n : ℕ) (α : ℝ) (z : Fin n → ℝ) :
    z ⬝ᵥ ((A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z) =
      (A n *ᵥ z) ⬝ᵥ (A n *ᵥ z) + α * (z ⬝ᵥ z) := by
  rw [add_mulVec, sq, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_mulVec, ← mulVec_transpose, Asymm, dotProduct_smul, smul_eq_mul]

lemma qfacts (α : ℝ) (hα : 0 < α) :
    0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
        ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t := by
  have hpos : 0 ≤ (2 + α) ^ 2 - 4 := by nlinarith
  set s := Real.sqrt ((2 + α) ^ 2 - 4) with hs
  have hs2 : s ^ 2 = (2 + α) ^ 2 - 4 := Real.sq_sqrt hpos
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq : q α = ((2 + α) - s) / 2 := rfl
  have hslt : s < 2 + α := by nlinarith
  have hsgt : α < s := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hq]; linarith
  · rw [hq]; linarith
  · rw [hq]; nlinarith
  · intro t ht
    rw [hq]
    by_contra hc
    push Not at hc
    nlinarith

lemma Wy (n : ℕ) (α : ℝ) (m : ℕ) :
    W (yhat n α) m = if m < n then q α ^ (m + 1) / (1 - q α) else 0 := by
  unfold W
  split_ifs <;> rfl

lemma WA {n : ℕ} (w : Fin n → ℝ) (m : ℕ) :
    W (A n *ᵥ w) m = if m < n then W w (n - 1 - m) - W w (n - m) else 0 := by
  by_cases h : m < n
  · rw [if_pos h, W, dif_pos h, Amul]
  · rw [if_neg h, W, dif_neg h]

lemma resid (n : ℕ) (α : ℝ) (hα : 0 < α) (i : Fin n) :
    ((A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ yhat n α) i =
      e1 n i + (if i.val = n - 1 then q α ^ (n + 1) / (1 - q α) else 0) := by
  obtain ⟨h0, h1, h2, -⟩ := qfacts α hα
  have hD : (1 - q α) ≠ 0 := by linarith
  have hi := i.isLt
  rw [add_mulVec, sq, ← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    Amul, WA, WA]
  simp only [Wy, e1, smul_eq_mul]
  set Q := q α
  have hI : (1 - Q) * (1 - Q)⁻¹ = 1 := mul_inv_cancel₀ hD
  have ea : n - 1 - i.val < n := by omega
  have eb : n - 1 - (n - 1 - i.val) = i.val := by omega
  have ec : n - (n - 1 - i.val) = i.val + 1 := by omega
  rw [if_pos ea, eb, ec, if_pos hi]
  by_cases hz : i.val = 0
  · have hn : ¬ (n - i.val < n) := by omega
    rw [if_neg hn, if_pos hz]
    by_cases hl : i.val + 1 < n
    · have hne : ¬ (i.val = n - 1) := by omega
      rw [if_pos hl, if_neg hne, hz, yhat, hz]
      simp only [div_eq_mul_inv]
      linear_combination hI - (1 - Q)⁻¹ * h2
    · have hne : i.val = n - 1 := by omega
      rw [if_neg hl, if_pos hne, yhat, hz]
      have hn1 : n = 1 := by omega
      rw [hn1]
      simp only [div_eq_mul_inv]
      linear_combination hI - (1 - Q)⁻¹ * h2
  · have hn : n - i.val < n := by omega
    have ed : n - 1 - (n - i.val) = i.val - 1 := by omega
    have ee : n - (n - i.val) = i.val := by omega
    rw [if_pos hn, if_neg hz, ed, ee, if_pos hi, if_pos (by omega : i.val - 1 < n), yhat]
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    by_cases hl : i.val + 1 < n
    · have hne : ¬ (i.val = n - 1) := by omega
      rw [if_pos hl, if_neg hne, hk]
      simp only [Nat.add_sub_cancel]
      simp only [div_eq_mul_inv]
      linear_combination (-((1 - Q)⁻¹ * Q ^ (k + 1))) * h2
    · have hne : i.val = n - 1 := by omega
      rw [if_neg hl, if_pos hne, hk]
      have hn1 : n = k + 2 := by omega
      rw [hn1]
      simp only [Nat.add_sub_cancel]
      simp only [div_eq_mul_inv]
      linear_combination (-((1 - Q)⁻¹ * Q ^ (k + 1))) * h2

lemma Wv {n k : ℕ} (v : Fin n → ℝ) (hv : ∀ i : Fin n, k ≤ i.val → v i = 0) (m : ℕ)
    (hm : k ≤ m) : W v m = 0 := by
  unfold W
  split_ifs with h
  · exact hv ⟨m, h⟩ hm
  · rfl

theorem part1 : ∀ (n k : ℕ) (v : Fin n → ℝ), 1 ≤ k → k + 1 ≤ n →
      (∀ i : Fin n, k ≤ i.val → v i = 0) →
      ∀ i : Fin n, k + 1 ≤ i.val → ((A n ^ 2) *ᵥ v) i = 0 := by
  intro n k v _ _ hv i hi
  have hl := i.isLt
  rw [sq, ← mulVec_mulVec, Amul, WA, WA]
  have e1 : n - 1 - (n - 1 - i.val) = i.val := by omega
  have e2 : n - (n - 1 - i.val) = i.val + 1 := by omega
  have e3 : n - 1 - (n - i.val) = i.val - 1 := by omega
  have e4 : n - (n - i.val) = i.val := by omega
  rw [e1, e2, e3, e4, Wv v hv _ (by omega), Wv v hv _ (by omega), Wv v hv _ (by omega)]
  simp

theorem part2 : ∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α →
      (0 < q α ∧ q α < 1 ∧ 1 - (2 + α) * q α + q α ^ 2 = 0 ∧
        ∀ t : ℝ, 1 - (2 + α) * t + t ^ 2 = 0 → q α ≤ t) ∧
      ∃ y : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y = e1 n ∧
        (∀ z : Fin n → ℝ, (A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = e1 n → z = y) ∧
        Real.sqrt (∑ i, (yhat n α i - y i) ^ 2) ≤ q α ^ (n + 1) / (α * (1 - q α)) := by
  intro n α hn hα
  refine ⟨qfacts α hα, ?_⟩
  obtain ⟨h0, h1, -, -⟩ := qfacts α hα
  set M := A n ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ) with hM
  have inj : Function.Injective M.mulVec := by
    intro a b hab
    have h0 : M *ᵥ (a - b) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.2 hab
    have hq := quad n α (a - b)
    rw [← hM, h0, dotProduct_zero] at hq
    have := dself_nonneg (A n *ᵥ (a - b))
    have h3 := dself_nonneg (a - b)
    have h4 : (a - b) ⬝ᵥ (a - b) = 0 := by nlinarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h4)
  have hU : IsUnit M := mulVec_injective_iff_isUnit.1 inj
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 hU (e1 n)
  refine ⟨y, hy, fun z hz => inj (hz.trans hy.symm), ?_⟩
  set r := q α ^ (n + 1) / (1 - q α) with hr
  have hD : (1 - q α) ≠ 0 := by linarith
  have hr1 : r * (1 - q α) = q α ^ (n + 1) := by rw [hr]; field_simp
  have hr0 : 0 ≤ r := by rw [hr]; apply div_nonneg (pow_nonneg h0.le _); linarith
  set e := yhat n α - y with he
  have hMe : M *ᵥ e = fun i => if i.val = n - 1 then r else 0 := by
    rw [he, mulVec_sub, hy]
    funext i
    rw [Pi.sub_apply, resid n α hα i]
    ring
  have hq := quad n α e
  rw [← hM, hMe] at hq
  have hlast : (n - 1) < n := by omega
  have hdot : e ⬝ᵥ (fun i : Fin n => if i.val = n - 1 then r else 0) = e ⟨n - 1, hlast⟩ * r := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single ⟨n - 1, hlast⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  have hS : e ⬝ᵥ e = ∑ i, (yhat n α i - y i) ^ 2 := by
    simp only [dotProduct, he, Pi.sub_apply, sq]
  set S := ∑ i, (yhat n α i - y i) ^ 2
  have hS0 : 0 ≤ S := by rw [← hS]; exact dself_nonneg e
  have hle : e ⟨n - 1, hlast⟩ ^ 2 ≤ S := by
    rw [← hS]
    simp only [dotProduct, ← sq]
    exact Finset.single_le_sum (f := fun i => e i ^ 2) (fun i _ => sq_nonneg (e i))
      (Finset.mem_univ _)
  have habs : |e ⟨n - 1, hlast⟩| ≤ Real.sqrt S := Real.abs_le_sqrt hle
  have hA := dself_nonneg (A n *ᵥ e)
  rw [hdot, hS] at hq
  set t := Real.sqrt S
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = S := Real.sq_sqrt hS0
  have hmain : α * t ^ 2 ≤ t * r := by
    have := le_abs_self (e ⟨n - 1, hlast⟩)
    nlinarith
  have key : α * t ≤ r := by
    rcases ht0.lt_or_eq with htp | htz
    · nlinarith
    · rw [← htz]; simpa using hr0
  rw [le_div_iff₀ (mul_pos hα (by linarith))]
  nlinarith

end OMA.W205.Z

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07481.main :=
  ⟨OMA.W205.Z.part1, OMA.W205.Z.part2⟩
