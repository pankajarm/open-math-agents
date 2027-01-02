import OMAStatements.S_mo_362279_c2
import Mathlib

/-!
Let a be positive and suppose h is positive everywhere, integrable, and satisfies
h (x + a) <= h x for every x. Writing F c for the integral of h over the interval from c to c + a,
translation invariance of Lebesgue measure turns the pointwise inequality into F (c + a) <= F c, so
F (-(k * a)) is at least F 0 for every natural k. Cutting the half line below 0 into the
consecutive pieces of length a therefore gives N * F 0 as a lower bound for the integral of h over
a bounded interval, for every N, while F 0 is positive; this contradicts integrability.
The case of a negative a follows by composing h with the reflection x to -x.
-/

namespace P362279

open MeasureTheory intervalIntegral

/-- The integral of `h` over one step of length `a` starting at `c`. -/
noncomputable def F (h : ℝ → ℝ) (a c : ℝ) : ℝ := ∫ x in c..(c + a), h x

lemma F_step (h : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hint : Integrable h volume) (hmono : ∀ x, h (x + a) ≤ h x) (c : ℝ) :
    F h a (c + a) ≤ F h a c := by
  have h1 : F h a (c + a) = ∫ x in c..(c + a), h (x + a) := by
    rw [integral_comp_add_right]
    unfold F
    ring_nf
  rw [h1]
  refine integral_mono_on (by linarith) ?_ ?_ (fun x _ => hmono x)
  · exact ((hint.comp_add_right a).intervalIntegrable)
  · exact hint.intervalIntegrable

lemma F_ge (h : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hint : Integrable h volume) (hmono : ∀ x, h (x + a) ≤ h x) :
    ∀ k : ℕ, F h a 0 ≤ F h a (-((k : ℝ) * a)) := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
      refine ih.trans ?_
      have hc := F_step h a ha hint hmono (-(((n : ℝ) + 1) * a))
      have he : -(((n : ℝ) + 1) * a) + a = -((n : ℝ) * a) := by ring
      rw [he] at hc
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this] at hc
      exact hc

lemma sum_ge (h : ℝ → ℝ) (a : ℝ) (ha : 0 < a)
    (hint : Integrable h volume) (hmono : ∀ x, h (x + a) ≤ h x) :
    ∀ N : ℕ, (N : ℝ) * F h a 0 ≤ ∫ x in (-((N : ℝ) * a))..(0 : ℝ), h x := by
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
      have hsplit : (∫ x in (-(((n : ℕ) + 1 : ℝ) * a))..(-((n : ℝ) * a)), h x)
            + (∫ x in (-((n : ℝ) * a))..(0 : ℝ), h x)
          = ∫ x in (-(((n : ℕ) + 1 : ℝ) * a))..(0 : ℝ), h x :=
        integral_add_adjacent_intervals hint.intervalIntegrable
          hint.intervalIntegrable
      have hfirst : F h a 0 ≤ ∫ x in (-(((n : ℕ) + 1 : ℝ) * a))..(-((n : ℝ) * a)), h x := by
        have := F_ge h a ha hint hmono (n + 1)
        unfold F at this
        have he : -(((n + 1 : ℕ) : ℝ) * a) + a = -((n : ℝ) * a) := by push_cast; ring
        rw [he] at this
        have he2 : (((n : ℕ) + 1 : ℝ)) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [he2]
        exact this
      have hcast : ((n + 1 : ℕ) : ℝ) = ((n : ℕ) + 1 : ℝ) := by push_cast; ring
      rw [hcast]
      calc ((n : ℝ) + 1) * F h a 0 = F h a 0 + (n : ℝ) * F h a 0 := by ring
        _ ≤ (∫ x in (-(((n : ℕ) + 1 : ℝ) * a))..(-((n : ℝ) * a)), h x)
              + (∫ x in (-((n : ℝ) * a))..(0 : ℝ), h x) := by
            exact add_le_add hfirst ih
        _ = ∫ x in (-(((n : ℕ) + 1 : ℝ) * a))..(0 : ℝ), h x := hsplit

lemma core (a : ℝ) (ha : 0 < a) (h : ℝ → ℝ) (hpos : ∀ x, 0 < h x)
    (hint : Integrable h volume) (hmono : ∀ x, h (x + a) ≤ h x) : False := by
  have hm : 0 < F h a 0 := by
    unfold F
    rw [integral_of_le (by linarith : (0 : ℝ) ≤ 0 + a)]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (hpos x).le) (hint.integrableOn)]
    have hsupp : Function.support h ∩ Set.Ioc (0 : ℝ) (0 + a) = Set.Ioc (0 : ℝ) (0 + a) := by
      apply Set.inter_eq_self_of_subset_right
      intro x _
      exact (hpos x).ne'
    rw [hsupp, Real.volume_Ioc]
    simp only [zero_add, sub_zero]
    exact ENNReal.ofReal_pos.mpr ha
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, h x) / F h a 0)
  have h1 : (N : ℝ) * F h a 0 ≤ ∫ x in (-((N : ℝ) * a))..(0 : ℝ), h x := sum_ge h a ha hint hmono N
  have h2 : (∫ x in (-((N : ℝ) * a))..(0 : ℝ), h x) ≤ ∫ x, h x := by
    rw [integral_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N] : -((N : ℝ) * a) ≤ 0)]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => (hpos x).le)
  have h3 : (∫ x, h x) / F h a 0 < N := hN
  rw [div_lt_iff₀ hm] at h3
  linarith

end P362279

open P362279 in
theorem OMA.solution : type_of% @OMA.S_mo_362279_c2.main := by
  rintro a ha ⟨h, hpos, hint, hratio⟩
  have hmono : ∀ x, h (x + a) ≤ h x := by
    intro x
    have := hratio x
    rwa [abs_of_pos (hpos _), div_le_one (hpos x)] at this
  rcases lt_or_gt_of_ne ha with hneg | hpos'
  · refine core (-a) (by linarith) (fun x => h (-x)) (fun x => hpos _) ?_ ?_
    · exact hint.comp_neg
    · intro x
      have := hmono (-x)
      have he : -(x + -a) = -x + a := by ring
      rw [he]
      exact this
  · exact core a hpos' h hpos hint hmono
