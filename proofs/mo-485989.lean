import OMAStatements.S_mo_485989
import Mathlib

namespace OMA.W225

open OMA.S_mo_485989
open scoped Pointwise

noncomputable def R3 : Submodule (ZMod 2) (P 3) :=
  Submodule.span (ZMod 2)
    {MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2}

def e1 : Fin 3 → ZMod 2 := ![1, 0, 0]
def e2 : Fin 3 → ZMod 2 := ![0, 1, 0]
def e3 : Fin 3 → ZMod 2 := ![0, 0, 1]

theorem lin_add (l : P 3) (hl : l ∈ linearForms 3) (p q : Fin 3 → ZMod 2) :
    MvPolynomial.eval (p + q) l = MvPolynomial.eval p l + MvPolynomial.eval q l := by
  unfold linearForms at hl
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]; ring
  | smul a x _ hx => rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, MvPolynomial.smul_eval, hx]; ring

theorem R3_id (r : P 3) (hr : r ∈ R3) :
    MvPolynomial.eval (e1 + e3) r = MvPolynomial.eval e1 r + MvPolynomial.eval e3 r ∧
    MvPolynomial.eval (e2 + e3) r = MvPolynomial.eval e2 r + MvPolynomial.eval e3 r ∧
    MvPolynomial.eval (e1 + e2) r =
      MvPolynomial.eval e1 r + MvPolynomial.eval e2 r + MvPolynomial.eval e3 r := by
  unfold R3 at hr
  induction hr using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl <;> simp [e1, e2, e3]
  | zero => simp
  | add x y _ _ hx hy =>
    obtain ⟨h1, h2, h3⟩ := hx
    obtain ⟨k1, k2, k3⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add, map_add, map_add, h1, k1]; ring
    · rw [map_add, map_add, map_add, h2, k2]; ring
    · rw [map_add, map_add, map_add, map_add, h3, k3]; ring
  | smul a x _ hx =>
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, MvPolynomial.smul_eval, h1]; ring
    · rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, MvPolynomial.smul_eval, h2]; ring
    · rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, MvPolynomial.smul_eval,
        MvPolynomial.smul_eval, h3]; ring

theorem bits : ∀ a1 a2 b1 b2 c1 c2 : ZMod 2,
    (a1 + c1) * (a2 + c2) = a1 * a2 + c1 * c2 →
    (b1 + c1) * (b2 + c2) = b1 * b2 + c1 * c2 →
    (a1 + b1) * (a2 + b2) = a1 * a2 + b1 * b2 + c1 * c2 → c1 * c2 = 0 := by
  decide

theorem prod_e3 (l1 l2 : P 3) (h1 : l1 ∈ linearForms 3) (h2 : l2 ∈ linearForms 3)
    (hr : l1 * l2 ∈ R3) : MvPolynomial.eval e3 l1 * MvPolynomial.eval e3 l2 = 0 := by
  obtain ⟨k1, k2, k3⟩ := R3_id _ hr
  simp only [map_mul, lin_add l1 h1, lin_add l2 h2] at k1 k2 k3
  exact bits _ _ _ _ _ _ k1 k2 k3

theorem not_generated : ¬ generated R3 := by
  intro hg
  unfold generated at hg
  simp only at hg
  let S : Submodule (ZMod 2) (P 3) :=
    LinearMap.ker ((MvPolynomial.aeval e3 : P 3 →ₐ[ZMod 2] ZMod 2).toLinearMap)
  have hS : ∀ u : P 3, u ∈ S ↔ MvPolynomial.eval e3 u = 0 := by
    intro u
    simp [S, MvPolynomial.aeval_eq_eval]
  have hq : (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 2 : P 3) ∈ R3 :=
    Submodule.subset_span (by simp)
  have hle : R3 ≤ S := by
    rw [hg]
    apply sup_le
    · refine le_trans inf_le_right ?_
      rw [Submodule.span_le]
      rintro u ⟨w1, hw1, w2, hw2, rfl⟩
      have hw1' := prod_e3 w1 w1 hw1.1 hw1.1 (by rw [← sq]; exact hw1.2)
      have hz : MvPolynomial.eval e3 w1 = 0 := mul_self_eq_zero.mp hw1'
      show _ ∈ S
      rw [hS, map_mul, hz, zero_mul]
    · rw [Submodule.span_le]
      rintro u ⟨hu, w1, hw1, w2, hw2, rfl⟩
      show _ ∈ S
      rw [hS, map_mul]
      exact prod_e3 w1 w2 hw1 hw2 hu
  have := (hS _).mp (hle hq)
  simp [e3] at this

theorem total_X (i : Fin 3) : total (MvPolynomial.X i : P 3) =
    Polynomial.C (MvPolynomial.X i) + Polynomial.C (MvPolynomial.X i ^ 2) * Polynomial.X := by
  simp [total]

theorem coeff_zero_total (p : P 3) : (total p).coeff 0 = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [total]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.mul_coeff_zero, hp, total_X]; simp

theorem c1_mul (a b : P 3) : (total (a * b)).coeff 1 =
    a * (total b).coeff 1 + (total a).coeff 1 * b := by
  rw [map_mul, Polynomial.mul_coeff_one, coeff_zero_total, coeff_zero_total]

theorem c1_X (i : Fin 3) : (total (MvPolynomial.X i : P 3)).coeff 1 = MvPolynomial.X i ^ 2 := by
  rw [total_X, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_of_ne_zero one_ne_zero, zero_add]

theorem c1_sq (i : Fin 3) : (total (MvPolynomial.X i ^ 2 : P 3)).coeff 1 = 0 := by
  rw [sq, c1_mul, c1_X]
  linear_combination (MvPolynomial.X i ^ 3) * (CharTwo.two_eq_zero : (2 : P 3) = 0)

theorem closed_one : closed R3 1 := by
  intro p hp
  have hx0 : (MvPolynomial.X 0 ^ 2 : P 3) ∈ Ideal.span (R3 : Set (P 3)) :=
    Ideal.subset_span (Submodule.subset_span (by simp))
  have hx1 : (MvPolynomial.X 1 ^ 2 : P 3) ∈ Ideal.span (R3 : Set (P 3)) :=
    Ideal.subset_span (Submodule.subset_span (by simp))
  have hR : ∀ r ∈ R3, (total r).coeff 1 ∈ Ideal.span (R3 : Set (P 3)) := by
    intro r hr
    unfold R3 at hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [c1_sq]; exact Ideal.zero_mem _
      · rw [c1_sq]; exact Ideal.zero_mem _
      · rw [map_add, Polynomial.coeff_add, c1_mul, c1_X, c1_X, c1_sq, add_zero]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx1) (Ideal.mul_mem_right _ _ hx0)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ hx hy
    | smul a x _ hx =>
      rw [MvPolynomial.smul_eq_C_mul, c1_mul]
      have : (total (MvPolynomial.C a : P 3)).coeff 1 = 0 := by simp [total]
      rw [this, zero_mul, add_zero]
      exact Ideal.mul_mem_left _ _ hx
  unfold Ideal.span at hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact hR x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Polynomial.coeff_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx0 hx =>
    rw [smul_eq_mul, c1_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hx0)

theorem R3_le : R3 ≤ Submodule.span (ZMod 2)
    ((linearForms 3 : Set (P 3)) * (linearForms 3 : Set (P 3))) := by
  have hX : ∀ i : Fin 3, (MvPolynomial.X i : P 3) ∈ (linearForms 3 : Set (P 3)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hXX : ∀ i j : Fin 3, (MvPolynomial.X i * MvPolynomial.X j : P 3) ∈
      Submodule.span (ZMod 2) ((linearForms 3 : Set (P 3)) * (linearForms 3 : Set (P 3))) :=
    fun i j => Submodule.subset_span (Set.mul_mem_mul (hX i) (hX j))
  unfold R3
  rw [Submodule.span_le]
  rintro x (rfl | rfl | rfl)
  · rw [sq]; exact hXX 0 0
  · rw [sq]; exact hXX 1 1
  · rw [sq]; exact Submodule.add_mem _ (hXX 0 1) (hXX 2 2)

end OMA.W225

theorem OMA.solution : type_of% @OMA.S_mo_485989.main := by
  intro hall
  exact OMA.W225.not_generated ((hall 3 OMA.W225.R3 OMA.W225.R3_le).2.mp OMA.W225.closed_one)
