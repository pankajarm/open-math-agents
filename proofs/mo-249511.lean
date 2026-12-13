import OMAStatements.S_mo_249511
import Mathlib
-- Credit: @pankajarm
namespace OMA.X213w7_249511
open OMA.S_mo_249511 (comm)

theorem pairsum {A : Type} [Ring A] (n : ℕ) (c X : Fin n → A)
    (hc2 : ∀ i : Fin n, c i * c i = -1)
    (hanti : ∀ i j : Fin n, i ≠ j → c i * c j = -(c j * c i))
    (hcX : ∀ i j : Fin n, c i * X j = X j * c i) :
    (∑ i : Fin n, c i * X i) * (∑ i : Fin n, c i * X i) +
      (∑ i : Fin n, c i * X i) * (∑ i : Fin n, c i * X i) =
    (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (X i) (X j)) +
      (-2 : ℤ) • ∑ i : Fin n, X i * X i := by
  have hDD : (∑ i : Fin n, c i * X i) * (∑ i : Fin n, c i * X i) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * (X i * X j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hcX j i
    calc c i * X i * (c j * X j) = c i * (X i * c j) * X j := by noncomm_ring
      _ = c i * (c j * X i) * X j := by rw [this]
      _ = c i * c j * (X i * X j) := by noncomm_ring
  have hswap : (∑ i : Fin n, ∑ j : Fin n, c i * c j * (X i * X j)) =
      ∑ i : Fin n, ∑ j : Fin n, c j * c i * (X j * X i) := Finset.sum_comm
  rw [hDD]
  conv_lhs => arg 2; rw [hswap]
  rw [← Finset.sum_add_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, (c i * c j * (X i * X j) + c j * c i * (X j * X i)) =
      ∑ j ∈ Finset.univ.erase i, c i * c j * comm (X i) (X j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun h => (Finset.mem_erase.1 hj).1 (h ▸ rfl)
    rw [hanti j i (Ne.symm hij), OMA.S_mo_249511.comm]
    noncomm_ring
  rw [hrest, hc2 i]
  unfold OMA.S_mo_249511.comm
  simp only [sub_self, mul_zero, neg_mul, one_mul]
  abel

theorem part1 : ∀ (A : Type) [Ring A] [Algebra ℝ A] (n : ℕ)
      (c nabla1 nabla2 : Fin n → A),
      (∀ i : Fin n, c i * c i = -1) →
      (∀ i j : Fin n, i ≠ j → c i * c j = -(c j * c i)) →
      (∀ i j : Fin n, c i * nabla1 j = nabla1 j * c i) →
      (∀ i j : Fin n, c i * nabla2 j = nabla2 j * c i) →
      (∀ i j : Fin n, nabla1 i * nabla2 j = nabla2 j * nabla1 i) →
      let D : A := ∑ i : Fin n, c i * (nabla1 i + nabla2 i)
      D * D =
        (-(∑ i : Fin n, nabla1 i * nabla1 i)) +
        (-(∑ i : Fin n, nabla2 i * nabla2 i)) -
        (2 : ℝ) • (∑ i : Fin n, nabla1 i * nabla2 i) +
        (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla1 i) (nabla1 j)) +
        (1 / 2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (nabla2 i) (nabla2 j)) := by
  intro A _ _ n c a b hc2 hanti hca hcb hab D
  have hP := pairsum n c (fun i => a i + b i) hc2 hanti
    (fun i j => by rw [mul_add, add_mul, hca, hcb])
  have hcommsplit : ∀ i j, comm (a i + b i) (a j + b j) = comm (a i) (a j) + comm (b i) (b j) := by
    intro i j
    simp only [OMA.S_mo_249511.comm, mul_add, add_mul]
    rw [hab i j, hab j i]
    abel
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (a i + b i) (a j + b j)) =
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (a i) (a j)) +
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * comm (b i) (b j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcommsplit, mul_add]
  rw [hsplit] at hP
  have hsq : ∑ i : Fin n, (a i + b i) * (a i + b i) =
      ∑ i, a i * a i + ∑ i, b i * b i + (2 : ℤ) • ∑ i, a i * b i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, mul_add, mul_add, ← hab i i, two_smul]; abel
  rw [hsq] at hP
  have key : D * D = (1/2 : ℝ) • (D * D + D * D) := by
    rw [← two_smul ℝ (D * D), smul_smul]; norm_num
  rw [key]
  change (1/2 : ℝ) • ((∑ i : Fin n, c i * (a i + b i)) * (∑ i : Fin n, c i * (a i + b i)) +
    (∑ i : Fin n, c i * (a i + b i)) * (∑ i : Fin n, c i * (a i + b i))) = _
  rw [hP]
  simp only [← Int.cast_smul_eq_zsmul ℝ] at hP ⊢
  module

theorem part2 : ∀ (s₁ s₂ : ℝ), s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
      let r : ℝ := 2
      let ω₁ : ℂ := (s₁ : ℂ) * Complex.I
      let R₂ : ℂ := -(1 / 2 : ℂ) * ((s₂ : ℂ) * Complex.I)
      let lichTerm : ℂ := -(1 / 2 : ℂ) * (ω₁ * ω₁)
      let twistTerm : ℂ := ω₁ * R₂
      lichTerm = (r / 4 : ℂ) ∧
      twistTerm = ((s₁ * s₂) / 2 : ℂ) ∧
      (s₁ = 1 ∧ s₂ = -1 → twistTerm ≠ 0 ∧ lichTerm + twistTerm = 0) := by
  intro s₁ s₂ h1 h2 r ω₁ R₂ l t
  have h1c : (s₁ : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  refine ⟨?_, ?_, ?_⟩
  · simp only [l, ω₁, r]
    push_cast
    linear_combination (1/2 : ℂ) * h1c - (1/2:ℂ) * (s₁:ℂ)^2 * Complex.I_sq
  · simp only [t, ω₁, R₂]
    linear_combination (-(1/2 : ℂ) * s₁ * s₂) * Complex.I_sq
  · rintro ⟨rfl, rfl⟩
    simp only [l, t, ω₁, R₂]
    push_cast
    refine ⟨?_, ?_⟩
    · ring_nf; rw [Complex.I_sq]; norm_num
    · ring_nf

end OMA.X213w7_249511

theorem OMA.solution : type_of% @OMA.S_mo_249511.main :=
  ⟨OMA.X213w7_249511.part1, OMA.X213w7_249511.part2⟩
