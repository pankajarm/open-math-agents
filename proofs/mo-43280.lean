import OMAStatements.S_mo_43280
import Mathlib
-- Credit: @pankajarm

open Polynomial

theorem OMA.mo43280_part1 {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module S M]
    (ρ : R →+* S) {ι : Type*} [DecidableEq ι] (s : Finset ι) (e : ι → R)
    (h1 : ∀ i ∈ s, e i * e i = e i)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0)
    (h3 : ∑ i ∈ s, e i = 1) :
    (∀ i ∈ s, ρ (e i) * ρ (e i) = ρ (e i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ρ (e i) * ρ (e j) = 0) ∧
    (∑ i ∈ s, ρ (e i) = 1) ∧
    (∀ m : M, ∑ i ∈ s, ρ (e i) • m = m) := by
  have hs : ∑ i ∈ s, ρ (e i) = 1 := by rw [← map_sum, h3, map_one]
  refine ⟨fun i hi => by rw [← map_mul, h1 i hi], fun i hi j hj hij => by
    rw [← map_mul, h2 i hi j hj hij, map_zero], hs, fun m => ?_⟩
  rw [← Finset.sum_smul, hs, one_smul]

theorem OMA.mo43280_part2 (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
    (β : ∀ i, H i → H (i + 1))
    (B : (∀ k, H k) → (∀ k, H k))
    (hB : ∀ (x : ∀ k, H k) (i : ℕ), B x (i + 1) = β i (x i))
    (P : ℕ → (∀ k, H k) → (∀ k, H k))
    (hP_same : ∀ (i : ℕ) (x : ∀ k, H k), P i x i = x i)
    (hP_diff : ∀ (i k : ℕ) (x : ∀ k, H k), k ≠ i → P i x k = 0)
    (hcomm : ∀ (i : ℕ) (x : ∀ k, H k), B (P i x) = P i (B x)) :
    ∀ (i : ℕ) (v : H i), β i v = 0 := by
  intro i v
  let x : ∀ k, H k := Pi.single i v
  have h := congrFun (hcomm i x) (i + 1)
  rw [hB, hP_same, hP_diff i (i + 1) _ (by omega)] at h
  simpa [x] using h

theorem OMA.mo43280_part3 {R : Type*} [Ring R] (deg₁ : R →+ ℤ)
    (h : ∀ r : R, ∃ k : ℤ, deg₁ r = 2 * k) :
    (¬ ∃ e₀ : R, deg₁ e₀ = 1) ∧
    (∀ (x : R), deg₁ x = 2 → (1 / 2 : ℚ) * (deg₁ x : ℚ) = 1) := by
  refine ⟨?_, fun x hx => ?_⟩
  · rintro ⟨e, he⟩
    obtain ⟨k, hk⟩ := h e
    omega
  · rw [hx]; norm_num

theorem OMA.mo43280_part4 :
    ((∀ (a b : ℤ) (p : Polynomial ℤ),
        p.eval a = 1 → p.eval b = 0 → (a - b) ∣ 1) ∧
      (¬ ∃ p : Polynomial ℤ, p.eval 2 = 1 ∧ p.eval 4 = 0) ∧
      (∃ e₀ e₁ e₂ : Polynomial ℚ,
        e₀ + e₁ + e₂ = 1 ∧
        e₀.eval 1 = 1 ∧ e₀.eval 2 = 0 ∧ e₀.eval 4 = 0 ∧
        e₁.eval 1 = 0 ∧ e₁.eval 2 = 1 ∧ e₁.eval 4 = 0 ∧
        e₂.eval 1 = 0 ∧ e₂.eval 2 = 0 ∧ e₂.eval 4 = 1)) := by
  have key : ∀ (a b : ℤ) (p : Polynomial ℤ),
      p.eval a = 1 → p.eval b = 0 → (a - b) ∣ 1 := by
    intro a b p ha hb
    have := Polynomial.sub_dvd_eval_sub a b p
    rwa [ha, hb, sub_zero] at this
  refine ⟨key, ?_, ?_⟩
  · rintro ⟨p, h2, h4⟩
    have h := key 2 4 p h2 h4
    norm_num at h
  · refine ⟨C (1 / 3 : ℚ) * (X - C 2) * (X - C 4),
      C (-1 / 2 : ℚ) * (X - C 1) * (X - C 4),
      1 - C (1 / 3 : ℚ) * (X - C 2) * (X - C 4) - C (-1 / 2 : ℚ) * (X - C 1) * (X - C 4),
      by ring, ?_⟩
    simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, OMA.mo43280_part4⟩
  · intros; apply OMA.mo43280_part1 <;> assumption
  · intro H _ β B hB P hs hd hc; exact OMA.mo43280_part2 H β B hB P hs hd hc
  · intros; apply OMA.mo43280_part3; assumption
