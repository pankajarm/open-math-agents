import OMAStatements.S_mo_339800
import Mathlib
-- Credit: @pankajarm

namespace OMA.X244w1D
open OMA.S_mo_339800

theorem form_zero {d : ℕ} (a : Fin d → ℂ) (A B C D : ℂ) (i : Fin d) :
    form a (A * (-(D - a i * B)) + B * (C - a i * A)) (C * (-(D - a i * B)) + D * (C - a i * A)) = 0 := by
  unfold form
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  ring

theorem det_zero_of_single (d : ℕ) (hd : 2 ≤ d) (a : Fin d → ℂ) (ha : Function.Injective a)
    (A B C D : ℂ) (hs : single d (fun s t => form a (A*s+B*t) (C*s+D*t))) : A*D-B*C = 0 := by
  obtain ⟨c, l, m, hc, hlm, hF⟩ := hs
  by_contra hΔ
  have hz : ∀ i : Fin d, l * (-(D - a i * B)) + m * (C - a i * A) = 0 := by
    intro i
    have := hF (-(D - a i * B)) (C - a i * A)
    beta_reduce at this
    rw [form_zero] at this
    have h2 := (mul_eq_zero.mp this.symm).resolve_left hc
    exact pow_eq_zero_iff (by omega) |>.mp h2
  have h0 := hz ⟨0, by omega⟩
  have h1 := hz ⟨1, by omega⟩
  have hne : a ⟨1, by omega⟩ - a ⟨0, by omega⟩ ≠ 0 := by
    intro h; have := ha (sub_eq_zero.mp h); simp [Fin.ext_iff] at this
  have hdet : (a ⟨1, by omega⟩ - a ⟨0, by omega⟩) * (A*D-B*C) ≠ 0 := mul_ne_zero hne hΔ
  rcases hlm with hl | hm
  · apply hdet
    have : l * ((a ⟨1, by omega⟩ - a ⟨0, by omega⟩) * (A*D-B*C)) = 0 := by
      linear_combination (C - a ⟨1, by omega⟩ * A) * h0 - (C - a ⟨0, by omega⟩ * A) * h1
    exact (mul_eq_zero.mp this).resolve_left hl
  · apply hdet
    have : m * ((a ⟨1, by omega⟩ - a ⟨0, by omega⟩) * (A*D-B*C)) = 0 := by
      linear_combination (D - a ⟨1, by omega⟩ * B) * h0 - (D - a ⟨0, by omega⟩ * B) * h1
    exact (mul_eq_zero.mp this).resolve_left hm

theorem single_of_det (d : ℕ) (hd : 1 ≤ d) (a : Fin d → ℂ) (A B C D : ℂ)
    (hne : ∃ s t : ℂ, form a (A*s+B*t) (C*s+D*t) ≠ 0) (hΔ : A*D-B*C = 0) :
    single d (fun s t => form a (A*s+B*t) (C*s+D*t)) := by
  suffices h : ∃ c l m : ℂ, ∀ s t, form a (A*s+B*t) (C*s+D*t) = c * (l*s + m*t)^d by
    obtain ⟨c, l, m, hF⟩ := h
    obtain ⟨s0, t0, h0⟩ := hne
    refine ⟨c, l, m, ?_, ?_, hF⟩
    · rintro rfl; apply h0; rw [hF]; simp
    · by_contra hlm; push Not at hlm
      apply h0; rw [hF, hlm.1, hlm.2]; simp; omega
  by_cases hAB : A = 0 ∧ B = 0
  · obtain ⟨rfl, rfl⟩ := hAB
    refine ⟨1, C, D, fun s t => ?_⟩
    simp [form]
  · obtain ⟨μ, hC, hD⟩ : ∃ μ : ℂ, C = μ * A ∧ D = μ * B := by
      by_cases hA : A = 0
      · have hB : B ≠ 0 := fun h => hAB ⟨hA, h⟩
        refine ⟨D / B, ?_, ?_⟩
        · subst hA
          have : B * C = 0 := by linear_combination -hΔ
          rw [(mul_eq_zero.mp this).resolve_left hB]; simp
        · field_simp
      · refine ⟨C / A, ?_, ?_⟩
        · field_simp
        · field_simp; linear_combination hΔ
    refine ⟨∏ i, (μ - a i), A, B, fun s t => ?_⟩
    unfold form
    rw [Finset.prod_congr rfl (fun i _ => show C * s + D * t - a i * (A * s + B * t)
        = (μ - a i) * (A * s + B * t) by rw [hC, hD]; ring), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem solution' : type_of% @OMA.S_mo_339800.main := by
  intro d hd a ha
  refine ⟨fun A B C D hne => ⟨det_zero_of_single d (by omega) a ha A B C D,
    single_of_det d (by omega) a A B C D hne⟩, fun s t => ?_, fun hs => ?_⟩
  · simp [form]
  · have h := det_zero_of_single d (by omega) a ha 1 0 0 1 (by simpa using hs)
    norm_num at h

end OMA.X244w1D

theorem OMA.solution : type_of% @OMA.S_mo_339800.main := OMA.X244w1D.solution'
