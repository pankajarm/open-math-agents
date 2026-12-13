import OMAStatements.S_mo_434419
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_434419

theorem x198c_single (m : ℤ) (u v : ℕ × ℕ) (c d : ℚ) :
    ksMul m (Finsupp.single u c) (Finsupp.single v d) =
      Finsupp.single (u.1 + v.1, u.2 + v.2)
        (((-1 : ℚ) ^ (m * ((u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ)))) * c * d) := by
  unfold ksMul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem x198c_zero_left (m : ℤ) (g : (ℕ × ℕ) →₀ ℚ) : ksMul m 0 g = 0 := by
  unfold ksMul; simp

theorem x198c_zero_right (m : ℤ) (f : (ℕ × ℕ) →₀ ℚ) : ksMul m f 0 = 0 := by
  unfold ksMul; simp

theorem x198c_add_left (m : ℤ) (f₁ f₂ g : (ℕ × ℕ) →₀ ℚ) :
    ksMul m (f₁ + f₂) g = ksMul m f₁ g + ksMul m f₂ g := by
  unfold ksMul
  rw [Finsupp.sum_add_index']
  · intro u; simp
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    apply Finsupp.sum_congr
    intro v _
    rw [← Finsupp.single_add]; congr 1; ring

theorem x198c_add_right (m : ℤ) (f g₁ g₂ : (ℕ × ℕ) →₀ ℚ) :
    ksMul m f (g₁ + g₂) = ksMul m f g₁ + ksMul m f g₂ := by
  unfold ksMul
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro u _
  rw [Finsupp.sum_add_index']
  · intro v; simp
  · intro v d₁ d₂
    rw [← Finsupp.single_add]; congr 1; ring

theorem x198c_smul_left (m : ℤ) (r : ℚ) (f g : (ℕ × ℕ) →₀ ℚ) :
    ksMul m (r • f) g = r • ksMul m f g := by
  unfold ksMul
  rw [Finsupp.sum_smul_index' (by intro u; simp), Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro u _
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro v _
  rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring

theorem x198c_smul_right (m : ℤ) (r : ℚ) (f g : (ℕ × ℕ) →₀ ℚ) :
    ksMul m f (r • g) = r • ksMul m f g := by
  unfold ksMul
  rw [Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro u _
  rw [Finsupp.sum_smul_index' (by intro v; simp), Finsupp.smul_sum]
  apply Finsupp.sum_congr
  intro v _
  rw [Finsupp.smul_single, smul_eq_mul]; congr 1; ring

theorem x198c_assoc_single (m : ℤ) (u v w : ℕ × ℕ) (c d e : ℚ) :
    ksMul m (ksMul m (Finsupp.single u c) (Finsupp.single v d)) (Finsupp.single w e) =
      ksMul m (Finsupp.single u c) (ksMul m (Finsupp.single v d) (Finsupp.single w e)) := by
  rw [x198c_single, x198c_single, x198c_single, x198c_single]
  simp only [add_assoc]
  congr 1
  have hne : (-1 : ℚ) ≠ 0 := by norm_num
  have e1 : ((-1 : ℚ) ^ (m * (((u.1 + v.1 : ℕ) : ℤ) * (w.2 : ℤ) - ((u.2 + v.2 : ℕ) : ℤ) * (w.1 : ℤ)))) *
      ((-1 : ℚ) ^ (m * ((u.1 : ℤ) * (v.2 : ℤ) - (u.2 : ℤ) * (v.1 : ℤ)))) =
      ((-1 : ℚ) ^ (m * ((u.1 : ℤ) * ((v.2 + w.2 : ℕ) : ℤ) - (u.2 : ℤ) * ((v.1 + w.1 : ℕ) : ℤ)))) *
      ((-1 : ℚ) ^ (m * ((v.1 : ℤ) * (w.2 : ℤ) - (v.2 : ℤ) * (w.1 : ℤ)))) := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne]
    congr 1
    push_cast; ring
  linear_combination (c * d * e) * e1

theorem x198c_assoc (m : ℤ) (f g h : (ℕ × ℕ) →₀ ℚ) :
    ksMul m (ksMul m f g) h = ksMul m f (ksMul m g h) := by
  induction f using Finsupp.induction_linear with
  | zero => simp [x198c_zero_left]
  | add f₁ f₂ h₁ h₂ => rw [x198c_add_left, x198c_add_left, h₁, h₂, x198c_add_left]
  | single u c =>
    induction g using Finsupp.induction_linear with
    | zero => simp [x198c_zero_left, x198c_zero_right]
    | add g₁ g₂ h₁ h₂ => rw [x198c_add_right, x198c_add_left, h₁, h₂, x198c_add_left, x198c_add_right]
    | single v d =>
      induction h using Finsupp.induction_linear with
      | zero => simp [x198c_zero_right]
      | add h₁ h₂ k₁ k₂ => rw [x198c_add_right, k₁, k₂, x198c_add_right, x198c_add_right]
      | single w e => exact x198c_assoc_single m u v w c d e

theorem x198c_one_left (m : ℤ) (f : (ℕ × ℕ) →₀ ℚ) : ksMul m ksOne f = f := by
  unfold ksMul ksOne
  rw [Finsupp.sum_single_index]
  · conv_rhs => rw [← Finsupp.sum_single f]
    apply Finsupp.sum_congr
    intro v _
    simp
  · simp

theorem x198c_one_right (m : ℤ) (f : (ℕ × ℕ) →₀ ℚ) : ksMul m f ksOne = f := by
  unfold ksMul ksOne
  conv_rhs => rw [← Finsupp.sum_single f]
  apply Finsupp.sum_congr
  intro v _
  rw [Finsupp.sum_single_index]
  · simp
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_434419.main := by
  intro m
  refine ⟨?_, fun f => ⟨x198c_one_left m f, x198c_one_right m f⟩, x198c_assoc m,
    x198c_add_left m, x198c_add_right m,
    fun r f g => ⟨x198c_smul_left m r f g, x198c_smul_right m r f g⟩⟩
  intro a b c d
  rw [x198c_single, Finsupp.smul_single, smul_eq_mul]
  simp
