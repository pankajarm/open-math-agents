import OMAStatements.S_mo_451266
import Mathlib
-- Credit: @pankajarm

namespace X213c

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
  [CStarRing A] [Nontrivial A]

theorem smul_one_inj {r s : ℝ} (h : ((r : ℝ) : ℂ) • (1 : A) = ((s : ℝ) : ℂ) • (1 : A)) :
    r = s := by
  have h2 : (((r - s : ℝ) : ℂ)) • (1 : A) = 0 := by
    rw [Complex.ofReal_sub, sub_smul, h, sub_self]
  have h3 := congrArg norm h2
  rw [norm_smul, CStarRing.norm_one, mul_one, norm_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_eq_zero] at h3
  linarith

theorem norm_sq_of {a : A} (hs : star a = a) {r : ℝ} (h : a * a = ((r : ℝ) : ℂ) • (1 : A)) :
    ‖a‖ ^ 2 = |r| := by
  have := CStarRing.norm_star_mul_self (x := a)
  rw [hs, h, norm_smul, CStarRing.norm_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs] at this
  rw [sq, ← this]

theorem nonneg_of {a : A} (hs : star a = a) {r : ℝ} (h : a * a = ((r : ℝ) : ℂ) • (1 : A)) :
    0 ≤ r := by
  by_contra hr
  push Not at hr
  set s : ℝ := Real.sqrt (-r) with hsdef
  have hs2 : s * s = -r := Real.mul_self_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set x : A := ((s : ℝ) : ℂ) • (1 : A) + Complex.I • a with hx
  have hstar : star x = ((s : ℝ) : ℂ) • (1 : A) - Complex.I • a := by
    rw [hx]
    simp [hs, sub_eq_add_neg]
  have hxx : star x * x = 0 := by
    rw [hstar, hx]
    have e : (((s : ℝ) : ℂ) • (1 : A) - Complex.I • a) * (((s : ℝ) : ℂ) • (1 : A) + Complex.I • a)
        = (((s : ℝ) : ℂ) * (s : ℂ)) • (1 : A) + (Complex.I * (s : ℂ) - (s : ℂ) * Complex.I) • a
          - (Complex.I * Complex.I) • (a * a) := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      module
    rw [e, h, smul_smul, Complex.I_mul_I, mul_comm Complex.I, sub_self, zero_smul, add_zero,
      ← Complex.ofReal_mul, hs2, neg_one_mul, Complex.ofReal_neg, sub_self]
  have hx0 : x = 0 := by
    have := CStarRing.norm_star_mul_self (x := x)
    rw [hxx, norm_zero] at this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  have hIa : Complex.I • a = -(((s : ℝ) : ℂ) • (1 : A)) := by
    rw [hx] at hx0
    exact eq_neg_of_add_eq_zero_right hx0
  have hst := congrArg star hIa
  have hst2 : star (Complex.I • a) = -(Complex.I • a) := by simp [hs]
  have hst3 : star (-(((s : ℝ) : ℂ) • (1 : A))) = -(((s : ℝ) : ℂ) • (1 : A)) := by simp
  rw [hst2, hst3, neg_inj] at hst
  have hss : ((s : ℝ) : ℂ) • (1 : A) = ((-s : ℝ) : ℂ) • (1 : A) := by
    rw [Complex.ofReal_neg, neg_smul, ← hIa, hst]
  have := smul_one_inj hss
  linarith

theorem sol (V : Submodule ℝ A) (B : A → A → ℝ)
      (hsa : ∀ a ∈ V, star a = a)
      (hB : ∀ a ∈ V, ∀ b ∈ V, a * b + b * a = ((2 * B a b : ℝ) : ℂ) • (1 : A)) :
      (∀ a ∈ V, a * a = ((B a a : ℝ) : ℂ) • (1 : A)) ∧
      (∀ a ∈ V, 0 ≤ B a a ∧ ‖a‖ ^ 2 = B a a ∧ (B a a = 0 ↔ a = 0)) ∧
      (∀ a ∈ V, ∀ b ∈ V, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := by
  have h1 : ∀ a ∈ V, a * a = ((B a a : ℝ) : ℂ) • (1 : A) := by
    intro a ha
    have := hB a ha a ha
    have h2 : (2 : ℂ) • (a * a) = (2 : ℂ) • (((B a a : ℝ) : ℂ) • (1 : A)) := by
      rw [two_smul, this, smul_smul]; push_cast; ring_nf
    exact smul_right_injective A (two_ne_zero) h2
  have h2 : ∀ a ∈ V, 0 ≤ B a a ∧ ‖a‖ ^ 2 = B a a ∧ (B a a = 0 ↔ a = 0) := by
    intro a ha
    have hnn := nonneg_of (hsa a ha) (h1 a ha)
    have hn := norm_sq_of (hsa a ha) (h1 a ha)
    rw [abs_of_nonneg hnn] at hn
    refine ⟨hnn, hn, ?_, ?_⟩
    · intro h0
      rw [h0] at hn
      exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp hn)
    · rintro rfl
      rw [← hn]; simp
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  have hab := hB a ha b hb
  have e1 : ((B (a + b) (a + b) : ℝ) : ℂ) • (1 : A) =
      ((B a a + 2 * B a b + B b b : ℝ) : ℂ) • (1 : A) := by
    rw [← h1 _ (V.add_mem ha hb)]
    have : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by noncomm_ring
    rw [this, h1 a ha, h1 b hb, hab]
    push_cast
    module
  have e2 : ((B (a - b) (a - b) : ℝ) : ℂ) • (1 : A) =
      ((B a a - 2 * B a b + B b b : ℝ) : ℂ) • (1 : A) := by
    rw [← h1 _ (V.sub_mem ha hb)]
    have : (a - b) * (a - b) = a * a - (a * b + b * a) + b * b := by noncomm_ring
    rw [this, h1 a ha, h1 b hb, hab]
    push_cast
    module
  rw [(h2 _ (V.add_mem ha hb)).2.1, (h2 _ (V.sub_mem ha hb)).2.1, (h2 a ha).2.1,
    (h2 b hb).2.1, smul_one_inj e1, smul_one_inj e2]
  ring

end X213c

theorem OMA.solution : type_of% @OMA.S_mo_451266.main := by
  intro A _ _ _ _ _ _ V B hsa hB
  exact X213c.sol V B hsa hB
