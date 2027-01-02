import OMAStatements.S_mo_68685_c2
import Mathlib

namespace Y6Tac
open OMA.S_mo_68685_c2 Polynomial

lemma root_of (P : ℂ[X]) (h : 0 < P.degree) : ∃ z, P.eval z = 0 := by
  obtain ⟨z, hz⟩ := Complex.exists_root h
  exact ⟨z, hz⟩

lemma factor (a b c : ℂ) : ∃ r1 r2 r3 : ℂ,
    ∀ x, p a b c x = (x - r1) * (x - r2) * (x - r3) * (x + (r1 + r2 + r3)) := by
  obtain ⟨r1, h1⟩ := root_of (X ^ 4 + C a * X ^ 2 + C b * X + C c) (by
    rw [show (X ^ 4 + C a * X ^ 2 + C b * X + C c : ℂ[X]).degree = 4 by compute_degree!]; norm_num)
  simp at h1
  obtain ⟨r2, h2⟩ := root_of (X ^ 3 + C r1 * X ^ 2 + C (a + r1 ^ 2) * X + C (b + a * r1 + r1 ^ 3)) (by
    rw [show (X ^ 3 + C r1 * X ^ 2 + C (a + r1 ^ 2) * X + C (b + a * r1 + r1 ^ 3) : ℂ[X]).degree = 3 by
      compute_degree!]; norm_num)
  simp at h2
  obtain ⟨r3, h3⟩ := root_of (X ^ 2 + C (r1 + r2) * X + C (a + r1 ^ 2 + r2 * (r1 + r2))) (by
    rw [show (X ^ 2 + C (r1 + r2) * X + C (a + r1 ^ 2 + r2 * (r1 + r2)) : ℂ[X]).degree = 2 by
      compute_degree!]; norm_num)
  simp at h3
  refine ⟨r1, r2, r3, fun x => ?_⟩
  unfold p
  linear_combination h1 + (x - r1) * h2 + ((x - r1) * (x - r2)) * h3

lemma coeffs (a b c r1 r2 r3 : ℂ)
    (h : ∀ x, p a b c x = (x - r1) * (x - r2) * (x - r3) * (x + (r1 + r2 + r3))) :
    a = r1*r2 + r1*r3 + r2*r3 - (r1+r2+r3)^2 ∧
    b = (r1*r2 + r1*r3 + r2*r3) * (r1 + r2 + r3) - r1*r2*r3 ∧
    c = -(r1*r2*r3*(r1+r2+r3)) := by
  have h0 := h 0
  have h1 := h 1
  have hm := h (-1)
  unfold p at h0 h1 hm
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * hm - h0
  · linear_combination (1/2 : ℂ) * h1 - (1/2 : ℂ) * hm
  · linear_combination h0

end Y6Tac

open Y6Tac OMA.S_mo_68685_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_68685_c2.main := by
  refine ⟨fun a b c => ?_, fun a b c hD hm => ?_⟩
  · obtain ⟨r1, r2, r3, hf⟩ := factor a b c
    obtain ⟨ha, hb, hc⟩ := coeffs a b c r1 r2 r3 hf
    set r4 := -(r1 + r2 + r3) with hr4
    have hDr : D a b c = ((r1-r2)*(r1-r3)*(r1-r4)*(r2-r3)*(r2-r4)*(r3-r4))^2 := by
      rw [ha, hb, hc, hr4]; unfold D; ring
    have hdp : ∀ x, dp a b x = (x-r2)*(x-r3)*(x-r4) + (x-r1)*(x-r3)*(x-r4) +
        (x-r1)*(x-r2)*(x-r4) + (x-r1)*(x-r2)*(x-r3) := by
      intro x; rw [ha, hb, hr4]; unfold dp; ring
    have hp : ∀ x, p a b c x = (x - r1) * (x - r2) * (x - r3) * (x - r4) := by
      intro x; rw [hf x, hr4]; ring
    rw [hDr]
    constructor
    · rintro ⟨r, hpr, hdr⟩
      rw [hp] at hpr
      rw [hdp] at hdr
      have : r = r1 ∨ r = r2 ∨ r = r3 ∨ r = r4 := by
        rcases mul_eq_zero.mp hpr with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact Or.inl (sub_eq_zero.mp h)
            · exact Or.inr (Or.inl (sub_eq_zero.mp h))
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
        · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h)))
      have key : (r1-r2)*(r1-r3)*(r1-r4)*(r2-r3)*(r2-r4)*(r3-r4) = 0 := by
        rcases this with h | h | h | h <;> rw [h] at hdr
        · have : (r1-r2)*(r1-r3)*(r1-r4) = 0 := by linear_combination hdr
          linear_combination ((r2-r3)*(r2-r4)*(r3-r4)) * this
        · have : (r2-r1)*(r2-r3)*(r2-r4) = 0 := by linear_combination hdr
          linear_combination (-(r1-r3)*(r1-r4)*(r3-r4)) * this
        · have : (r3-r1)*(r3-r2)*(r3-r4) = 0 := by linear_combination hdr
          linear_combination ((r1-r2)*(r1-r4)*(r2-r4)) * this
        · have : (r4-r1)*(r4-r2)*(r4-r3) = 0 := by linear_combination hdr
          linear_combination (-(r1-r2)*(r1-r3)*(r2-r3)) * this
      rw [key]; ring
    · intro h0
      have h0' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      have hpr : ∀ s t : ℂ, s = t → (s = r1 ∨ s = r2 ∨ s = r3 ∨ s = r4) →
          (t = r1 ∨ t = r2 ∨ t = r3 ∨ t = r4) → True := fun _ _ _ _ _ => trivial
      clear hpr
      have double : ∀ r, (r = r1 ∧ (r = r2 ∨ r = r3 ∨ r = r4)) ∨ (r = r2 ∧ (r = r3 ∨ r = r4)) ∨
          (r = r3 ∧ r = r4) → p a b c r = 0 ∧ dp a b r = 0 := by
        intro r hr
        rw [hp, hdp]
        rcases hr with ⟨h1, h | h | h⟩ | ⟨h1, h | h⟩ | ⟨h1, h⟩ <;>
          (rw [h1] at h; rw [h1, h]; constructor <;> ring)
      simp only [mul_eq_zero, sub_eq_zero] at h0'
      rcases h0' with ((((h | h) | h) | h) | h) | h
      · exact ⟨r1, double r1 (Or.inl ⟨rfl, Or.inl h⟩)⟩
      · exact ⟨r1, double r1 (Or.inl ⟨rfl, Or.inr (Or.inl h)⟩)⟩
      · exact ⟨r1, double r1 (Or.inl ⟨rfl, Or.inr (Or.inr h)⟩)⟩
      · exact ⟨r2, double r2 (Or.inr (Or.inl ⟨rfl, Or.inl h⟩))⟩
      · exact ⟨r2, double r2 (Or.inr (Or.inl ⟨rfl, Or.inr h⟩))⟩
      · exact ⟨r3, double r3 (Or.inr (Or.inr ⟨rfl, h⟩))⟩
  · set m := max ‖a‖ (max ‖b‖ ‖c‖) with hmdef
    have ha : ‖a‖ ≤ m := le_max_left _ _
    have hb : ‖b‖ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc : ‖c‖ ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have m0 : 0 ≤ m := le_trans (norm_nonneg _) ha
    have hE : 256 * c ^ 3 = 128 * a ^ 2 * c ^ 2 - 144 * a * b ^ 2 * c + 27 * b ^ 4 - 16 * a ^ 4 * c
        + 4 * a ^ 3 * b ^ 2 := by unfold D at hD; linear_combination hD
    have hn := congrArg norm hE
    have t1 : ‖(128 : ℂ) * a ^ 2 * c ^ 2‖ ≤ 128 * m ^ 4 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; norm_num
      have : ‖a‖ ^ 2 * ‖c‖ ^ 2 ≤ m ^ 4 := calc ‖a‖ ^ 2 * ‖c‖ ^ 2 ≤ m ^ 2 * m ^ 2 := by gcongr
        _ = m ^ 4 := by ring
      nlinarith
    have t2 : ‖(144 : ℂ) * a * b ^ 2 * c‖ ≤ 144 * m ^ 4 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow]; norm_num
      have : ‖a‖ * ‖b‖ ^ 2 * ‖c‖ ≤ m ^ 4 := calc ‖a‖ * ‖b‖ ^ 2 * ‖c‖ ≤ m * m ^ 2 * m := by gcongr
        _ = m ^ 4 := by ring
      nlinarith
    have t3 : ‖(27 : ℂ) * b ^ 4‖ ≤ 27 * m ^ 4 := by
      rw [norm_mul, norm_pow]; norm_num; gcongr
    have t4 : ‖(16 : ℂ) * a ^ 4 * c‖ ≤ 16 * m ^ 4 := by
      rw [norm_mul, norm_mul, norm_pow]; norm_num
      have hc1 : ‖c‖ ≤ 1 := le_trans hc hm
      have : ‖a‖ ^ 4 * ‖c‖ ≤ m ^ 4 := calc ‖a‖ ^ 4 * ‖c‖ ≤ m ^ 4 * 1 := by gcongr
        _ = m ^ 4 := by ring
      nlinarith
    have t5 : ‖(4 : ℂ) * a ^ 3 * b ^ 2‖ ≤ 4 * m ^ 4 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]; norm_num
      have hb2 : ‖b‖ ^ 2 ≤ m ^ 1 := calc ‖b‖ ^ 2 ≤ m ^ 2 := by gcongr
        _ ≤ m ^ 1 := pow_le_pow_of_le_one m0 hm (by norm_num)
      have ha3 : ‖a‖ ^ 3 ≤ m ^ 3 := by gcongr
      have h35 : ‖a‖ ^ 3 * ‖b‖ ^ 2 ≤ m ^ 3 * m ^ 1 := mul_le_mul ha3 hb2 (by positivity) (by positivity)
      have : ‖a‖ ^ 3 * ‖b‖ ^ 2 ≤ m ^ 4 := by
        have e : m ^ 3 * m ^ 1 = m ^ 4 := by ring
        linarith
      nlinarith
    have tri : ‖128 * a ^ 2 * c ^ 2 - 144 * a * b ^ 2 * c + 27 * b ^ 4 - 16 * a ^ 4 * c
        + 4 * a ^ 3 * b ^ 2‖ ≤ 319 * m ^ 4 := by
      have := norm_add_le (128 * a ^ 2 * c ^ 2 - 144 * a * b ^ 2 * c + 27 * b ^ 4 - 16 * a ^ 4 * c)
        (4 * a ^ 3 * b ^ 2)
      have := norm_sub_le (128 * a ^ 2 * c ^ 2 - 144 * a * b ^ 2 * c + 27 * b ^ 4) (16 * a ^ 4 * c)
      have := norm_add_le (128 * a ^ 2 * c ^ 2 - 144 * a * b ^ 2 * c) (27 * b ^ 4)
      have := norm_sub_le (128 * a ^ 2 * c ^ 2) (144 * a * b ^ 2 * c)
      linarith
    rw [← hn, norm_mul, norm_pow] at tri
    norm_num at tri
    nlinarith [pow_nonneg m0 4]
