import OMAStatements.S_mo_412576
import Mathlib.Tactic

namespace OMA.W11_412576
open OMA.S_mo_412576 Finset

lemma walsh_eq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    walshChar S x = ∏ i, (if i ∈ S then (if x i then (-1:ℝ) else 1) else 1) := by
  unfold walshChar
  rw [Finset.prod_ite_mem, Finset.univ_inter]

lemma orth {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walshChar S x * walshChar T x = if S = T then (2:ℝ)^n else 0 := by
  simp_rw [walsh_eq, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (f := fun i (b : Bool) => (if i ∈ S then (if b then (-1:ℝ) else 1) else 1) * (if i ∈ T then (if b then (-1:ℝ) else 1) else 1))]
  have h : ∀ i : Fin n, (∑ b : Bool, (if i ∈ S then (if b then (-1:ℝ) else 1) else 1) * (if i ∈ T then (if b then (-1:ℝ) else 1) else 1)) = if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] <;> norm_num
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hST : S = T
  · subst hST; simp
  · rw [if_neg hST, if_neg]; intro h; exact hST (Finset.ext h)

lemma kernel {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), walshChar S y * walshChar S x = if y = x then (2:ℝ)^n else 0 := by
  unfold walshChar
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  have h : ∀ i : Fin n, (1 + (if y i then (-1:ℝ) else 1) * (if x i then (-1:ℝ) else 1)) = if y i = x i then 2 else 0 := by
    intro i
    by_cases hy : y i <;> by_cases hx : x i <;> simp [hy, hx] <;> norm_num
  simp_rw [h]
  rw [Fintype.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases hxy : y = x
  · subst hxy; simp
  · rw [if_neg hxy, if_neg]; intro h; exact hxy (funext h)

theorem inversion {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x := by
  unfold fourierCoeff
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y : Fin n → Bool, ∑ S : Finset (Fin n), ((2:ℝ)^n)⁻¹ * (f y * walshChar S y) * walshChar S x = ((2:ℝ)^n)⁻¹ * f y * (∑ S : Finset (Fin n), walshChar S y * walshChar S x) := by
    intro y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  simp_rw [this, kernel]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp

theorem parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (f x) ^ 2 := by
  have h1 : ∀ S, (fourierCoeff f S)^2 = ((2:ℝ)^n)⁻¹ * ∑ x, f x * (fourierCoeff f S * walshChar S x) := by
    intro S
    have e : fourierCoeff f S = ((2:ℝ)^n)⁻¹ * ∑ x, f x * walshChar S x := rfl
    rw [sq]
    nth_rewrite 2 [e]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, ← inversion f x, sq]

end OMA.W11_412576

theorem OMA.solution : type_of% @OMA.S_mo_412576.main := by
  intro n
  refine ⟨fun S T => ?_, fun f x => OMA.W11_412576.inversion f x, fun f => OMA.W11_412576.parseval f⟩
  rw [OMA.W11_412576.orth]
  split_ifs <;> simp
