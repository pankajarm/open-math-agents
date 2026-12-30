import OMAStatements.S_oeis_a338075_c2
import Mathlib

namespace OMA.P338075c2

open MvPowerSeries

/-- Trinomial coefficient. -/
def T (i j k : ℕ) : ℚ :=
  ((i + j + k).factorial : ℚ) / ((i.factorial : ℚ) * (j.factorial : ℚ) * (k.factorial : ℚ))

theorem T_i (i j k : ℕ) (h : 1 ≤ i) :
    T (i - 1) j k = (i : ℚ) / ((i : ℚ) + j + k) * T i j k := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have e : a + 1 + j + k = (a + j + k) + 1 := by omega
  simp only [T, Nat.add_sub_cancel, e, Nat.factorial_succ]
  have h1 : ((a + j + k).factorial : ℚ) ≠ 0 := by positivity
  have h2 : (a.factorial : ℚ) ≠ 0 := by positivity
  have h3 : (j.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h5 : ((a : ℚ) + 1 + j + k) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem T_j (i j k : ℕ) (h : 1 ≤ j) :
    T i (j - 1) k = (j : ℚ) / ((i : ℚ) + j + k) * T i j k := by
  have h1 : ∀ a b c, T a b c = T b a c := by
    intro a b c; unfold T; rw [Nat.add_comm a b]; ring
  rw [h1, T_i j i k h, h1 j i k]; ring

theorem T_k (i j k : ℕ) (h : 1 ≤ k) :
    T i j (k - 1) = (k : ℚ) / ((i : ℚ) + j + k) * T i j k := by
  have h1 : ∀ a b c, T a b c = T c b a := by
    intro a b c; unfold T; rw [show a + b + c = c + b + a by omega]; ring
  rw [h1, T_i k j i h, h1 k j i]; ring

/-- The expansion of `1/(1 - x - y - z)`. -/
noncomputable def H : MvPowerSeries (Fin 3) ℚ := fun m => T (m 0) (m 1) (m 2)

theorem coeff_H (m : Fin 3 →₀ ℕ) : coeff m H = T (m 0) (m 1) (m 2) := rfl

theorem coeff_mul_X' (G : MvPowerSeries (Fin 3) ℚ) (s : Fin 3) (m : Fin 3 →₀ ℕ) :
    coeff m (G * X s) = if 1 ≤ m s then coeff (m - Finsupp.single s 1) G else 0 := by
  classical
  rw [X_def, coeff_mul_monomial, mul_one]
  have : (Finsupp.single s 1 ≤ m) ↔ 1 ≤ m s := by
    constructor
    · intro h; simpa using h s
    · intro h t
      by_cases hts : t = s
      · subst hts; simpa using h
      · simp [Finsupp.single_apply, Ne.symm hts]
  simp only [this]

theorem H_mul : H * (1 - X 0 - X 1 - X 2) = 1 := by
  classical
  ext m
  rw [mul_sub, mul_sub, mul_sub, mul_one, map_sub, map_sub, map_sub,
    coeff_mul_X', coeff_mul_X', coeff_mul_X', coeff_H, coeff_H, coeff_H, coeff_H, coeff_one]
  simp only [Finsupp.tsub_apply, Finsupp.single_apply]
  simp only [Fin.isValue, if_true, show ((0 : Fin 3) = 1) = False by simp,
    show ((0 : Fin 3) = 2) = False by simp, show ((1 : Fin 3) = 0) = False by simp,
    show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 0) = False by simp,
    show ((2 : Fin 3) = 1) = False by simp, if_false, Nat.sub_zero]
  have hm : m = 0 ↔ (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩
      ext s; fin_cases s <;> simp [h0, h1, h2]
  generalize m 0 = i at *
  generalize m 1 = j at *
  generalize m 2 = k at *
  by_cases h : i = 0 ∧ j = 0 ∧ k = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [if_pos (hm.mpr ⟨rfl, rfl, rfl⟩)]
    simp [T]
  · rw [if_neg (fun hh => h (hm.mp hh))]
    have hpos : ((i : ℚ) + j + k) ≠ 0 := by
      have : 0 < i + j + k := by omega
      exact_mod_cast this.ne'
    have hi : (if 1 ≤ i then T (i - 1) j k else 0) = (i : ℚ) / ((i : ℚ) + j + k) * T i j k := by
      split_ifs with h1
      · exact T_i i j k h1
      · have : i = 0 := by omega
        subst this; simp
    have hj : (if 1 ≤ j then T i (j - 1) k else 0) = (j : ℚ) / ((i : ℚ) + j + k) * T i j k := by
      split_ifs with h1
      · exact T_j i j k h1
      · have : j = 0 := by omega
        subst this; simp
    have hk : (if 1 ≤ k then T i j (k - 1) else 0) = (k : ℚ) / ((i : ℚ) + j + k) * T i j k := by
      split_ifs with h1
      · exact T_k i j k h1
      · have : k = 0 := by omega
        subst this; simp
    rw [hi, hj, hk]
    field_simp
    ring

/-- `t(n) = (3n)!/(n!)^3`. -/
def t (n : ℕ) : ℚ := ((3 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 3

/-- Manyama's formula, as in the earlier edition. -/
def a (n : ℕ) : ℚ := if n = 0 then t 0 else t (n - 1) + t n

theorem eq_mul_H (F : MvPowerSeries (Fin 3) ℚ)
    (hF : F * (1 - X 0 - X 1 - X 2) = 1 + X 0 * X 1 * X 2) :
    F = H + H * X 0 * X 1 * X 2 := by
  have : F = F * (1 - X 0 - X 1 - X 2) * H := by
    rw [mul_assoc, mul_comm (1 - X 0 - X 1 - X 2) H, H_mul, mul_one]
  rw [this, hF]; ring

theorem diag_eq (F : MvPowerSeries (Fin 3) ℚ)
    (hF : F * (1 - X 0 - X 1 - X 2) = 1 + X 0 * X 1 * X 2) (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm (fun _ : Fin 3 => n)) F = a n := by
  classical
  rw [eq_mul_H F hF, map_add, coeff_mul_X', coeff_H]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  have hT : ∀ r, T r r r = t r := by
    intro r; unfold T t; rw [show r + r + r = 3 * r by omega]; ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, hT]
  · have hn' : 1 ≤ n := hn
    rw [if_pos hn', coeff_mul_X', coeff_mul_X', coeff_H]
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    simp only [Fin.isValue, if_true, show ((0 : Fin 3) = 1) = False by simp,
      show ((0 : Fin 3) = 2) = False by simp, show ((1 : Fin 3) = 0) = False by simp,
      show ((1 : Fin 3) = 2) = False by simp, show ((2 : Fin 3) = 0) = False by simp,
      show ((2 : Fin 3) = 1) = False by simp, if_false, Nat.sub_zero]
    rw [if_pos hn', if_pos hn', hT, hT, a, if_neg (by omega)]
    ring

theorem hyp_coeff (n : ℕ) :
    (27 : ℚ) ^ n * ((ascPochhammer ℚ n).eval (-(-1 / 3)) * (ascPochhammer ℚ n).eval (-1 / 3 + 1)
      / ((ascPochhammer ℚ n).eval 1 * (n.factorial : ℚ))) = t n := by
  rw [ascPochhammer_eval_one]
  induction n with
  | zero => simp [t]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    have e : 3 * (n + 1) = 3 * n + 2 + 1 := by omega
    have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : t (n + 1) = t n * ((3 * (n : ℚ) + 1) * (3 * n + 2) * 3) / ((n : ℚ) + 1) ^ 2 := by
      unfold t
      rw [e, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [key, ← ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end OMA.P338075c2

open OMA.S_oeis_a338075_c2 OMA.P338075c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338075_c2.main := by
  refine ⟨⟨H + H * MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2, ?_, ?_⟩, ?_⟩
  · show (H + H * MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2)
        * (1 - MvPowerSeries.X 0 - MvPowerSeries.X 1 - MvPowerSeries.X 2) = _
    linear_combination (1 + MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2) * H_mul
  · intro G hG
    exact eq_mul_H G hG
  · intro F hF
    have hd : ∀ n, diag F n = a n := fun n => diag_eq F hF n
    refine ⟨?_, ?_⟩
    · ext n
      rw [PowerSeries.coeff_mk, hd]
      rcases n with _ | n
      · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_rescale]
        simp only [legendreNearOne, hyp, PowerSeries.coeff_mk]
        rw [hyp_coeff]
        simp [a]
      · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale,
          PowerSeries.coeff_rescale]
        simp only [legendreNearOne, hyp, PowerSeries.coeff_mk]
        rw [hyp_coeff, hyp_coeff]
        simp [a, add_comm]
    · intro n
      simp only [hd]
      simp [a, t, mul_add, Nat.factorial]; field_simp; ring
