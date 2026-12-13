import OMAStatements.S_arxiv_2407_10190
import Mathlib

namespace OMA.S_arxiv_2407_10190

open Ordinal

universe v

lemma lastExp (γ : Ordinal.{v}) (h : 0 < γ) : ∃ γ0 ε : Ordinal.{v}, γ = γ0 + ω ^ ε := by
  induction γ using WellFoundedLT.induction with
  | _ γ IH =>
  have hγ : γ ≠ 0 := h.ne'
  have hdm := div_add_mod γ (ω ^ log ω γ)
  by_cases hr : γ % ω ^ log ω γ = 0
  · rw [hr, add_zero] at hdm
    have hc : γ / ω ^ log ω γ < ω := div_opow_log_lt γ one_lt_omega0
    obtain ⟨n, hn⟩ := lt_omega0.1 hc
    rw [hn] at hdm
    cases n with
    | zero => simp at hdm; exact absurd hdm.symm hγ
    | succ m =>
      refine ⟨ω ^ log ω γ * (m : Ordinal), log ω γ, ?_⟩
      conv_lhs => rw [← hdm]
      rw [Nat.cast_succ, mul_add_one]
  · have hlt := mod_opow_log_lt_self ω hγ
    obtain ⟨r0, ε, hr0⟩ := IH _ hlt (pos_iff_ne_zero.2 hr)
    refine ⟨ω ^ log ω γ * (γ / ω ^ log ω γ) + r0, ε, ?_⟩
    rw [add_assoc, ← hr0, hdm]

lemma mult_iff (α β : Ordinal.{v}) : IsMultiple α (ω ^ β) ↔ 0 < α ∧ ω ^ β ∣ α := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨mul_pos (opow_pos β omega0_pos) hγ, ⟨γ, rfl⟩⟩
  · rintro ⟨hα, c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    rcases eq_or_ne c 0 with hc | hc
    · rw [hc, mul_zero] at hα; exact absurd hα (lt_irrefl 0)
    · exact pos_iff_ne_zero.2 hc

lemma part1 (α β : Ordinal.{v}) :
    IsMultiple α (ω ^ β) ↔ ∃ γ δ : Ordinal.{v}, α = γ + ω ^ δ ∧ β ≤ δ := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨g0, ε, rfl⟩ := lastExp g hg
    refine ⟨ω ^ β * g0, β + ε, ?_, le_self_add⟩
    rw [mul_add, opow_add]
  · rintro ⟨γ, δ, rfl, hβδ⟩
    have hdm := div_add_mod γ (ω ^ δ)
    have hmod : γ % ω ^ δ < ω ^ δ := mod_lt γ (opow_ne_zero δ omega0_ne_zero)
    have hE : γ + ω ^ δ = ω ^ δ * (γ / ω ^ δ + 1) := by
      conv_lhs => rw [← hdm]
      rw [add_assoc, add_omega0_opow hmod, mul_add_one]
    refine ⟨ω ^ (δ - β) * (γ / ω ^ δ + 1), ?_, ?_⟩
    · exact mul_pos (opow_pos _ omega0_pos) (lt_of_lt_of_le zero_lt_one le_add_self)
    · rw [hE, ← mul_assoc, ← opow_add, Ordinal.add_sub_cancel_of_le hβδ]

end OMA.S_arxiv_2407_10190

open OMA.S_arxiv_2407_10190 Ordinal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_10190.main := by
  refine ⟨part1, ?_⟩
  intro α₁ α₂ β h2
  constructor
  · intro hm
    obtain ⟨g0, ε, hg⟩ := lastExp α₂ h2
    rcases le_or_gt β ε with hβ | hβ
    · exact (part1 α₂ β).2 ⟨g0, ε, hg, hβ⟩
    · exfalso
      have hd := ((mult_iff _ _).1 hm).2
      rw [dvd_iff_mod_eq_zero] at hd
      have hdm := div_add_mod (α₁ + g0) (ω ^ β)
      have hmod : (α₁ + g0) % ω ^ β < ω ^ β := mod_lt _ (opow_ne_zero β omega0_ne_zero)
      have hε : ω ^ ε < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ
      have hsum : (α₁ + g0) % ω ^ β + ω ^ ε < ω ^ β :=
        isPrincipal_add_omega0_opow β hmod hε
      have : α₁ + α₂ = ω ^ β * ((α₁ + g0) / ω ^ β) + ((α₁ + g0) % ω ^ β + ω ^ ε) := by
        rw [hg, ← add_assoc, ← add_assoc, hdm]
      rw [this, mul_add_mod_self, mod_eq_of_lt hsum] at hd
      have hpos : 0 < ω ^ ε := opow_pos ε omega0_pos
      have : 0 < (α₁ + g0) % ω ^ β + ω ^ ε := lt_of_lt_of_le hpos le_add_self
      rw [hd] at this; exact lt_irrefl 0 this
  · intro hm
    obtain ⟨γ, δ, hγ, hβ⟩ := (part1 α₂ β).1 hm
    exact (part1 _ β).2 ⟨α₁ + γ, δ, by rw [hγ, add_assoc], hβ⟩
