import OMAStatements.S_mo_485468
import Mathlib

namespace OMA_H_S
open OMA.S_mo_485468

lemma lb (k n : ℕ) (hn : 0 < n) (h : n ≤ k) : 1 - 1/(n:ℚ) ≤ 1 - 1/(k:ℚ) := by
  have : 1/(k:ℚ) ≤ 1/(n:ℚ) := one_div_le_one_div_of_le (by exact_mod_cast hn) (by exact_mod_cast h)
  linarith

lemma ub (k : ℕ) : 1 - 1/(k:ℚ) ≤ 1 := by
  have : (0:ℚ) ≤ 1/(k:ℚ) := by positivity
  linarith

lemma sumlb (m : List ℕ) (h : ∀ k ∈ m, 2 ≤ k) :
    (m.length : ℚ)/2 ≤ (m.map (fun k => (1 : ℚ) - 1 / (k : ℚ))).sum := by
  induction m with
  | nil => simp
  | cons a t ih =>
    have h1 := lb a 2 (by norm_num) (h a (by simp))
    have h2 := ih (fun k hk => h k (by simp [hk]))
    simp at h1 h2 ⊢
    linarith

lemma key (g0 : ℕ) (m : List ℕ) (hs : m.Pairwise (· ≤ ·)) (h2 : ∀ k ∈ m, 2 ≤ k)
    (hp : 0 < rhFactor g0 m) : (1 : ℚ) / 42 ≤ rhFactor g0 m ∧ (rhFactor g0 m = 1 / 42 → g0 = 0 ∧ m = [2, 3, 7]) := by
  have big : (1:ℚ)/42 < rhFactor g0 m → (1 : ℚ) / 42 ≤ rhFactor g0 m ∧ (rhFactor g0 m = 1 / 42 → g0 = 0 ∧ m = [2, 3, 7]) :=
    fun h => ⟨h.le, fun e => by linarith⟩
  have hsum := sumlb m h2
  unfold rhFactor at *
  rcases (show g0 = 0 ∨ g0 = 1 ∨ 2 ≤ g0 by omega) with h | h | h
  rotate_left
  · subst h
    apply big
    cases m with
    | nil => simp at hp
    | cons a t =>
      have : (1:ℚ) ≤ ((a::t).length : ℚ) := by simp
      push_cast at *
      linarith
  · apply big
    have : (2:ℚ) ≤ g0 := by exact_mod_cast h
    have : (0:ℚ) ≤ (m.length:ℚ) := by positivity
    linarith
  subst h
  match m, hs, h2, hp, big, hsum with
  | [], _, _, hp, _, _ => norm_num at hp
  | [a], _, _, hp, _, _ =>
    have := ub a
    simp at hp this
    have : (0:ℚ) ≤ (a:ℚ)⁻¹ := by positivity
    linarith
  | [a, b], _, _, hp, _, _ =>
    simp at hp
    have : (0:ℚ) ≤ (a:ℚ)⁻¹ := by positivity
    have : (0:ℚ) ≤ (b:ℚ)⁻¹ := by positivity
    linarith
  | [a, b, c], hs, h2, hp, big, _ =>
    have ha : 2 ≤ a := h2 a (by simp)
    have hab : a ≤ b := by simp at hs; omega
    have hbc : b ≤ c := by simp at hs; omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hp big ⊢
    rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with h | h | h
    · subst h
      rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ 5 ≤ b by omega) with h | h | h | h
      · subst h
        have := ub c
        norm_num at hp this
        have : (0:ℚ) ≤ (c:ℚ)⁻¹ := by positivity
        linarith
      · subst h
        rcases (show c ≤ 6 ∨ c = 7 ∨ 8 ≤ c by omega) with h | h | h
        · interval_cases c <;> norm_num at hp
        · subst h
          norm_num
        · apply big
          have := lb c 8 (by norm_num) h
          norm_num at this ⊢
          linarith
      · subst h
        rcases (show c = 4 ∨ 5 ≤ c by omega) with h | h
        · subst h; norm_num at hp
        · apply big
          have := lb c 5 (by norm_num) h
          norm_num at this ⊢
          linarith
      · apply big
        have := lb b 5 (by norm_num) h
        have := lb c 5 (by norm_num) (le_trans h hbc)
        norm_num at *
        linarith
    · subst h
      rcases (show b = 3 ∨ 4 ≤ b by omega) with h | h
      · subst h
        rcases (show c = 3 ∨ 4 ≤ c by omega) with h | h
        · subst h; norm_num at hp
        · apply big
          have := lb c 4 (by norm_num) h
          norm_num at this ⊢
          linarith
      · apply big
        have := lb b 4 (by norm_num) h
        have := lb c 4 (by norm_num) (le_trans h hbc)
        norm_num at *
        linarith
    · apply big
      have := lb a 4 (by norm_num) h
      have := lb b 4 (by norm_num) (le_trans h hab)
      have := lb c 4 (by norm_num) (le_trans (le_trans h hab) hbc)
      norm_num at *
      linarith
  | [a, b, c, d], hs, h2, hp, big, _ =>
    have ha : 2 ≤ a := h2 a (by simp)
    have hab : a ≤ b := by simp at hs; omega
    have hbc : b ≤ c := by simp at hs; omega
    have hcd : c ≤ d := by simp at hs; omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hp big ⊢
    apply big
    rcases (show d = 2 ∨ 3 ≤ d by omega) with h | h
    · have : c = 2 := by omega
      have : b = 2 := by omega
      have : a = 2 := by omega
      subst_vars
      norm_num at hp
    · have := lb a 2 (by norm_num) ha
      have := lb b 2 (by norm_num) (le_trans ha hab)
      have := lb c 2 (by norm_num) (le_trans (le_trans ha hab) hbc)
      have := lb d 3 (by norm_num) h
      norm_num at *
      linarith
  | a :: b :: c :: d :: e :: t, _, _, _, big, hsum =>
    apply big
    have : (5:ℚ) ≤ ((a :: b :: c :: d :: e :: t).length : ℚ) := by
      exact_mod_cast (show 5 ≤ (a :: b :: c :: d :: e :: t).length by simp)
    push_cast at this hsum ⊢
    linarith

end OMA_H_S

open OMA.S_mo_485468 in
theorem OMA.solution : type_of% @OMA.S_mo_485468.main := by
  refine ⟨?_, ?_, by norm_num, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro g0 m hs h2 hp
    have k := OMA_H_S.key g0 m hs h2 hp
    refine ⟨k.1, k.2, ?_⟩
    rintro ⟨rfl, rfl⟩
    norm_num [rhFactor]
  · intro g G g0 m hg hs h2 he
    have hg' : (2:ℚ) ≤ g := by exact_mod_cast hg
    have hG : (0:ℚ) ≤ G := by positivity
    have hp : 0 < rhFactor g0 m := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hG (not_lt.mp h)
      linarith
    have k := (OMA_H_S.key g0 m hs h2 hp).1
    have := mul_le_mul_of_nonneg_left k hG
    have h3 : (G:ℚ) ≤ 84 * ((g:ℚ) - 1) := by linarith
    have h4 : ((84 * (g-1) : ℕ) : ℚ) = 84 * ((g:ℚ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
    rw [← h4] at h3
    exact_mod_cast h3
  · rintro x y z ⟨h1, h2, h3⟩
    have hx : x * y * z = 0 := by
      have : (x*y*z)^3 * 28 = 0 := by
        have e : z^3 * x^3 * y^3 = (-3*x^2*y) * (-3*y^2*z) * (-3*z^2*x) := by
          rw [show z^3 = -3*x^2*y by linear_combination h1, show x^3 = -3*y^2*z by linear_combination h2,
            show y^3 = -3*z^2*x by linear_combination h3]
        linear_combination e
      simpa using this
    rcases mul_eq_zero.mp hx with h | h
    rcases mul_eq_zero.mp h with h | h
    · subst h
      have hz : z = 0 := by simpa using h1
      subst hz
      have hy : y = 0 := by simpa using h3
      exact ⟨rfl, hy, rfl⟩
    · subst h
      have hx : x = 0 := by simpa using h2
      subst hx
      have hz : z = 0 := by simpa using h1
      exact ⟨rfl, rfl, hz⟩
    · subst h
      have hy : y = 0 := by simpa using h3
      subst hy
      have hx : x = 0 := by simpa using h2
      exact ⟨hx, rfl, rfl⟩
  · intro x y z
    simp [kleinQuartic]
  · simp [kleinQuartic]
  · intro G _ s1 s2 s3 h1 h2 h3 h4 h5 h6
    have i1 : s1⁻¹ = s1 := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h1)
    have i2 : s2⁻¹ = s2 := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h2)
    have i3 : s3⁻¹ = s3 := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact h3)
    have m2 : s2 * s2 = 1 := by rw [← pow_two]; exact h2
    have e : (s1 * s2) * (s2 * s3) = s1 * s3 := by
      rw [mul_assoc, ← mul_assoc s2, m2, one_mul]
    refine ⟨h4, h5, ?_, ?_, ?_, ?_⟩
    · rw [e, show s1 * s3 = (s3 * s1)⁻¹ by rw [mul_inv_rev, i1, i3], inv_pow, h6, inv_one]
    · simp only [mul_inv_rev, i1, i2, mul_assoc, m2, mul_one]
    · simp only [mul_inv_rev, i2, i3, ← mul_assoc, m2, one_mul]
    · simp only [mul_inv_rev, i1, i2, i3, mul_assoc]
      simp only [← mul_assoc, m2, one_mul]
  · have hm : (Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1 : Polynomial ℤ).Monic := by
      monicity!
    have hd : cos7Poly.natDegree = 3 := by unfold cos7Poly; compute_degree!
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    have hr' := (Polynomial.mem_roots'.mp hr).2
    have ha : Polynomial.aeval r (Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1 : Polynomial ℤ) = 0 := by
      simpa [cos7Poly, Polynomial.IsRoot, map_ofNat] using hr'
    obtain ⟨z, hz, hdv⟩ := exists_integer_of_is_root_of_monic hm ha
    have hdv' : z ∣ 1 := by simpa [Polynomial.coeff_X_pow, Polynomial.coeff_one] using hdv
    subst hz
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdv') with h | h <;> subst h <;> norm_num [cos7Poly, Polynomial.IsRoot] at hr'
  · let f : ℝ → ℝ := fun x => x^3 + x^2 - 2*x - 1
    have hf : Continuous f := by fun_prop
    obtain ⟨a, ha, fa⟩ := intermediate_value_Ioo (show (-2:ℝ) ≤ -1 by norm_num) hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) by norm_num [f])
    obtain ⟨b, hb, fb⟩ := intermediate_value_Ioo' (show (-1:ℝ) ≤ 0 by norm_num) hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (f 0) (f (-1)) by norm_num [f])
    obtain ⟨c, hc, fc⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 2 by norm_num) hf.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (f 0) (f 2) by norm_num [f])
    exact ⟨a, b, c, lt_trans ha.2 hb.1, lt_trans hb.2 hc.1, ha.1, hc.2, fa, fb, fc⟩
