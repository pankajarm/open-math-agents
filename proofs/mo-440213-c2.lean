import OMAStatements.S_mo_440213_c2
import Mathlib

namespace W4_mo_440213

open OMA.S_mo_440213_c2 Polynomial

/-- a matrix commuting with X and Y is scalar when there is no common eigenvector -/
theorem scalar {X Y Z : Matrix (Fin 2) (Fin 2) ℂ} (hX : Commute Z X) (hY : Commute Z Y)
    (h : NoCommonEigenvector X Y) : ∃ r : ℂ, Z = r • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Z)
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  have hv0 := hv.2
  have hZv : Z.mulVec v = r • v := by
    have := hv.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  refine ⟨r, ?_⟩
  by_contra hne
  let N := Z - r • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hN : N ≠ 0 := sub_ne_zero.mpr hne
  have hNv : ∀ w : Fin 2 → ℂ, N.mulVec w = 0 ↔ Z.mulVec w = r • w := by
    intro w
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hker : ∀ w : Fin 2 → ℂ, N.mulVec w = 0 → ∃ c : ℂ, w = c • v := by
    intro w hw
    have h1 := (hNv v).mpr hZv
    have hd : v 0 * w 1 - v 1 * w 0 = 0 := by
      by_contra hd
      apply hN
      have e : ∀ i, N i 0 * v 0 + N i 1 * v 1 = 0 ∧ N i 0 * w 0 + N i 1 * w 1 = 0 := by
        intro i
        have a := congrFun h1 i
        have b := congrFun hw i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at a b
        exact ⟨a, b⟩
      ext i j
      obtain ⟨a, b⟩ := e i
      fin_cases j
      · apply (mul_eq_zero.mp (?_ : N i 0 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hd
        linear_combination w 1 * a - v 1 * b
      · apply (mul_eq_zero.mp (?_ : N i 1 * (v 0 * w 1 - v 1 * w 0) = 0)).resolve_right hd
        linear_combination v 0 * b - w 0 * a
    by_cases h0 : v 0 = 0
    · have h2 : v 1 ≠ 0 := by
        intro h2; apply hv0; ext i; fin_cases i <;> simp [h0, h2]
      have h3 : w 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left h2
      refine ⟨w 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, h3]
      · simp [h2]
    · refine ⟨w 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        change w 1 = w 0 / v 0 * v 1
        field_simp
        linear_combination hd
  have hpres : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Commute Z A → ∃ c : ℂ, A.mulVec v = c • v := by
    intro A hA
    apply hker
    rw [hNv, Matrix.mulVec_mulVec, hA.eq, ← Matrix.mulVec_mulVec, hZv, Matrix.mulVec_smul]
  obtain ⟨a, ha⟩ := hpres X hX
  obtain ⟨b, hb⟩ := hpres Y hY
  exact h ⟨v, a, b, hv0, ha, hb⟩

theorem ev_torus (n : ℕ) (l m : ℂ) :
    ev (torusPoly n) l m = (l * m ^ n - 1) * (l * m ^ n + 1) := by
  simp [ev, torusPoly]
  ring

theorem part1 (p q : ℕ) (X Y T : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.det = 1) (hT : T.det = 1)
    (hXY : X ^ p = Y ^ q) (h : NoCommonEigenvector X Y) (v : Fin 2 → ℂ) (l m : ℂ) (hv : v ≠ 0)
    (hm : T.mulVec v = m • v) (hl : (X ^ p * T⁻¹ ^ (p * q)).mulVec v = l • v) :
    ev (torusPoly (p * q)) l m = 0 := by
  obtain ⟨r, hr⟩ := scalar (Z := X ^ p) ((Commute.refl X).pow_left p)
    (by rw [hXY]; exact (Commute.refl Y).pow_left q) h
  have hr2 : r ^ 2 = 1 := by
    have := congrArg Matrix.det hr
    rw [Matrix.det_pow, hX, one_pow, Matrix.det_smul, Matrix.det_one, mul_one] at this
    simpa using this.symm
  have hu : IsUnit T.det := by rw [hT]; exact isUnit_one
  have hi : m • T⁻¹.mulVec v = v := by
    rw [← Matrix.mulVec_smul, ← hm, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hu,
      Matrix.one_mulVec]
  have hpow : ∀ k : ℕ, m ^ k • (T⁻¹ ^ k).mulVec v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ T⁻¹, ← Matrix.mulVec_mulVec, pow_succ, mul_smul, ← Matrix.mulVec_smul, hi, ih]
  have h1 : (l * m ^ (p * q)) • v = r • v := by
    rw [mul_comm, mul_smul, ← hl, hr, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      smul_comm, hpow]
  have h2 : l * m ^ (p * q) = r := smul_left_injective ℂ hv h1
  rw [ev_torus, h2]
  linear_combination hr2

theorem irr (n : ℕ) (e : ℂ) (he : e ≠ 0) :
    Irreducible (C (X ^ n : ℂ[X]) * X + C (C e)) := by
  apply irreducible_C_mul_X_add_C
  · exact pow_ne_zero _ X_ne_zero
  · exact (isUnit_C.mpr he.isUnit).isRelPrime_right

theorem ev_fac (n : ℕ) (e l m : ℂ) : ev (C (X ^ n : ℂ[X]) * X + C (C e)) l m = l * m ^ n + e := by
  simp [ev]; ring

theorem inv_fac (n : ℕ) (e : ℂ) (he : e * e = 1) {F : ℂ[X][X]}
    (h : Associated F (C (X ^ n : ℂ[X]) * X + C (C e))) : IsInvariant F := by
  obtain ⟨u, hu⟩ := h.symm
  obtain ⟨w, hw, hw'⟩ := isUnit_iff.mp u.isUnit
  obtain ⟨c, hc, hc'⟩ := isUnit_iff.mp hw
  have hF : ∀ l m, ev F l m = (l * m ^ n + e) * c := by
    intro l m
    rw [← hu, ← hw', ← hc', ← ev_fac]
    simp [ev]
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  refine ⟨e, -1, -(n : ℤ), he0, fun l m hl hm => ?_⟩
  rw [hF, hF, zpow_neg, zpow_one, zpow_neg, zpow_natCast, inv_pow]
  field_simp
  linear_combination (-c) * he

theorem part2 (n : ℕ) (F : ℂ[X][X]) (hF : Irreducible F) (h : F ∣ torusPoly n) : IsInvariant F := by
  have h1 := irr n (-1) (by norm_num)
  have h2 := irr n 1 one_ne_zero
  have e : torusPoly n = (C (X ^ n : ℂ[X]) * X + C (C (-1))) * (C (X ^ n) * X + C (C 1)) := by
    rw [torusPoly]; simp [sub_eq_add_neg]
  rw [e] at h
  rcases hF.prime.dvd_or_dvd h with h | h
  · exact inv_fac n (-1) (by norm_num) (hF.associated_of_dvd h1 h)
  · exact inv_fac n 1 (by norm_num) (hF.associated_of_dvd h2 h)

end W4_mo_440213

theorem OMA.solution : type_of% @OMA.S_mo_440213_c2.main := by
  intro p q _ _
  exact ⟨fun X Y T hX _ hT hXY h v l m hv hm hl =>
    W4_mo_440213.part1 p q X Y T hX hT hXY h v l m hv hm hl,
    fun F hF h => W4_mo_440213.part2 (p * q) F hF h⟩
