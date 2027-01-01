import OMAStatements.S_mo_182599_c2
import Mathlib

namespace MO182599C2

open Polynomial

theorem upper {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)[X]) :
    OMA.S_mo_182599_c2.sumNorm ψ f ≤ p := by
  unfold OMA.S_mo_182599_c2.sumNorm
  calc ‖∑ x : ZMod p, ψ (f.eval x)‖ ≤ ∑ x : ZMod p, ‖ψ (f.eval x)‖ := norm_sum_le _ _
    _ = p := by simp [AddChar.norm_apply, ZMod.card]

theorem key {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)[X])
    (Z : Finset (ZMod p)) (hZ : ∀ x ∈ Z, f.eval x = 0) :
    2 * (Z.card : ℝ) - p ≤ OMA.S_mo_182599_c2.sumNorm ψ f := by
  unfold OMA.S_mo_182599_c2.sumNorm
  rw [← Finset.sum_compl_add_sum Z]
  have h1 : ∑ x ∈ Z, ψ (f.eval x) = (Z.card : ℂ) := by
    rw [Finset.sum_congr rfl (fun x hx => by rw [hZ x hx, AddChar.map_zero_eq_one])]
    simp
  have h2 : ‖∑ x ∈ Zᶜ, ψ (f.eval x)‖ ≤ (Zᶜ.card : ℝ) := by
    calc ‖∑ x ∈ Zᶜ, ψ (f.eval x)‖ ≤ ∑ x ∈ Zᶜ, ‖ψ (f.eval x)‖ := norm_sum_le _ _
      _ = Zᶜ.card := by simp [AddChar.norm_apply]
  have h3 : (Zᶜ.card : ℝ) = p - Z.card := by
    rw [Finset.card_compl, ZMod.card, Nat.cast_sub (by simpa [ZMod.card] using Z.card_le_univ)]
  rw [h1]
  have h4 : ‖((Z.card : ℕ) : ℂ)‖ = Z.card := by simp
  have := norm_sub_norm_le ((Z.card : ℂ)) (-(∑ x ∈ Zᶜ, ψ (f.eval x)))
  rw [norm_neg, sub_neg_eq_add, add_comm] at this
  linarith

theorem witness {p : ℕ} [Fact p.Prime] (d : ℕ) :
    ∃ f : (ZMod p)[X], f.natDegree = d ∧ ∃ Z : Finset (ZMod p),
      Z.card = min d p ∧ ∀ x ∈ Z, f.eval x = 0 := by
  set m := min d p
  have hm : m ≤ d := min_le_left _ _
  have hmp : m ≤ p := min_le_right _ _
  refine ⟨(∏ i ∈ Finset.range m, (X - C (i : ZMod p))) * X ^ (d - m), ?_,
    (Finset.range m).image (fun i : ℕ => (i : ZMod p)), ?_, ?_⟩
  · have hmon : (∏ i ∈ Finset.range m, (X - C (i : ZMod p))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    rw [hmon.natDegree_mul (monic_X_pow _), natDegree_prod_of_monic _ _
      (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      natDegree_X_pow]
    omega
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).1 hab
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [eval_mul, eval_prod, Finset.prod_eq_zero hi (by simp), zero_mul]

end MO182599C2

theorem OMA.solution : type_of% @OMA.S_mo_182599_c2.main := by
  intro p _ ψ
  refine ⟨fun f => MO182599C2.upper ψ f, fun d _ => ?_, fun d hd => ?_⟩
  · obtain ⟨f, hf, Z, hZ, hz⟩ := MO182599C2.witness (p := p) d
    refine ⟨f, hf, ?_⟩
    have := MO182599C2.key ψ f Z hz
    rw [hZ] at this
    exact_mod_cast this
  · obtain ⟨f, hf, Z, hZ, hz⟩ := MO182599C2.witness (p := p) d
    refine ⟨f, hf, le_antisymm (MO182599C2.upper ψ f) ?_⟩
    have := MO182599C2.key ψ f Z hz
    rw [hZ, min_eq_right hd] at this
    linarith
