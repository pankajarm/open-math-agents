import OMAStatements.S_mo_287139
import Mathlib

namespace OMA_H_S
open OMA.S_mo_287139

lemma assoc {G : Type} [Group G] [Fintype G] (f₁ f₂ f₃ : G → ℂ) :
    conv (conv f₁ f₂) f₃ = conv f₁ (conv f₂ f₃) := by
  funext g
  simp only [conv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine (Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_).symm
  simp [mul_assoc]

variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [Fintype N] [DecidablePred (· ∈ N)]
  (χ : N →* ℂˣ)

lemma unit_bi : IsBiWhit N χ (unitWhit N χ) := by
  intro a b g
  unfold unitWhit
  by_cases hg : g ∈ N
  · have h : (a:G) * g * b ∈ N := N.mul_mem (N.mul_mem a.2 hg) b.2
    rw [dif_pos h, dif_pos hg]
    have : (⟨(a:G) * g * b, h⟩ : N) = a * ⟨g, hg⟩ * b := rfl
    rw [this, map_mul, map_mul]
    push_cast
    ring
  · have h : (a:G) * g * b ∉ N := by
      rw [N.mul_mem_cancel_right b.2, N.mul_mem_cancel_left a.2]; exact hg
    rw [dif_neg h, dif_neg hg]; simp

lemma sumN (F : G → ℂ) (c : ℂ) (h0 : ∀ x, x ∉ N → F x = 0) (h1 : ∀ n : N, F n = (Fintype.card N : ℂ)⁻¹ * c) :
    ∑ x, F x = c := by
  have : ∑ x, F x = ∑ n : N, F n := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ N)) (by simp) F, Finset.sum_filter_of_ne]
    intro x _ hx
    by_contra h
    exact hx (h0 x h)
  rw [this, Finset.sum_congr rfl (fun n _ => h1 n)]
  simp

lemma left (f : G → ℂ) (hf : IsBiWhit N χ f) : conv (unitWhit N χ) f = f := by
  funext g
  refine sumN N _ _ (fun x hx => ?_) (fun n => ?_)
  · simp [unitWhit, hx]
  · have := hf n⁻¹ 1 g
    simp only [OneMemClass.coe_one, mul_one, map_one, Units.val_one, InvMemClass.coe_inv] at this
    rw [this, map_inv]
    simp [unitWhit]
    try rw [mul_assoc, mul_inv_cancel_left₀ (Units.ne_zero _)]

lemma right (f : G → ℂ) (hf : IsBiWhit N χ f) : conv f (unitWhit N χ) = f := by
  funext g
  unfold conv
  rw [← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft g))]
  refine sumN N _ _ (fun x hx => ?_) (fun n => ?_)
  · simp [unitWhit, hx]
  · have := hf 1 n⁻¹ g
    simp only [OneMemClass.coe_one, one_mul, map_one, Units.val_one, InvMemClass.coe_inv] at this
    simp [this, unitWhit, map_inv]
    ring_nf
    simp [mul_comm, mul_left_comm]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_287139.main := by
  refine ⟨fun G _ _ N _ _ χ => ⟨OMA_H_S.unit_bi N χ, ?_, OMA_H_S.left N χ, OMA_H_S.right N χ, OMA_H_S.assoc⟩, ?_⟩
  · intro f₁ f₂ h1 h2 a b g
    unfold OMA.S_mo_287139.conv
    rw [← Equiv.sum_comp (Equiv.mulLeft (a:G)), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 := h1 a 1 x
    have e2 := h2 1 b (x⁻¹ * g)
    simp only [OneMemClass.coe_one, mul_one, one_mul, map_one, Units.val_one] at e1 e2
    have : ((a:G) * x)⁻¹ * ((a:G) * g * b) = x⁻¹ * g * b := by group
    simp only [Equiv.coe_mulLeft, this, e1, e2]
    ring
  · intro Γ H _ _ gens S F hF k ρ
    induction hF using Algebra.adjoin_induction with
    | mem F hF =>
      obtain ⟨g, f, hf, rfl⟩ := hF
      exact hf (ρ g) k
    | algebraMap r => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy => simp [hx, hy]
