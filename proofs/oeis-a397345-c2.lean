import OMAStatements.S_oeis_a397345_c2
import Mathlib

/-!
Part (i) is the proof on upstream main (PR #26889 by @Solitude1312 and its later shorter
revisions) with renamed namespaces. Part (ii) is new. For E = exp(innerSeries b) the chain rule for
substitution gives E' = E * (innerSeries b)', and the linear equation Y' = Y * g with Y(0) = 1 has
one solution. The former edition's recursion says X C' = C * L for C = series and L = x A'/A,
and L = X * (innerSeries c)' for the coefficients c of C, so C solves the same equation. Conversely a
solution b of Y' = Y * (innerSeries b)' with b(0) = 1 is fixed coefficient by coefficient, since the
top coefficient enters with the factor 1/(5n) for n >= 2. Part (iii) follows from (i) and (ii).
Of the copied proof, the new part reuses only the unfolding step of the recursion (here `pr`).
-/

namespace OMA.P_oeis_a397345_c2

open PowerSeries OMA.S_oeis_a397345_c2

set_option maxHeartbeats 400000 in
theorem part_i : ∀ n : ℕ, Odd (series.coeff n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  let U : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).1
  let L : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).2
  let E (F : PowerSeries (ZMod 2)) := X * derivative (ZMod 2) F
  have hE : ∀ (F : PowerSeries (ZMod 2)) (n : ℕ), (E F).coeff n = (n : ZMod 2) * F.coeff n := fun F n => by
    cases n with
    | zero => simp [E]
    | succ n => dsimp only [E]; rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have pr : ∀ n, terms n = (let s := (U * L).coeff n
      let u := (if n = 1 then 1 else 0) + 5 * (n : ℤ) * s
      (u, (n : ℤ) * u - s)) := fun n => by
    have h0 : terms 0 = (0, 0) := by rw [terms]; simp
    have htr : ((PowerSeries.mk fun k => if _h : k < n then (terms k).1 else 0) *
        (PowerSeries.mk fun k => if _h : k < n then (terms k).2 else 0)).coeff n = (U * L).coeff n := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ h => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h; simp only [U, L, coeff_mk]
      split <;> split <;> first | rfl | simp [show i = 0 by omega, h0] | simp [show j = 0 by omega, h0]
    cases n with
    | zero => simp [h0, U, L]
    | succ k => conv_lhs => rw [terms]; rw [if_neg (by omega)]; dsimp only; rw [htr]
  let φ := Int.castRingHom (ZMod 2)
  let u := U.map φ; let l := L.map φ
  have hE2 : ∀ F, E (E F) = E F := fun F => by
    ext n; rw [hE, hE, ← mul_assoc, ← pow_two, ZMod.pow_card]
  have hu : u = X + E (u * l) := by
    ext n
    have h := congrArg (fun p : ℤ × ℤ => φ p.1) (pr n); dsimp only at h
    rw [map_add, coeff_X, hE, ← map_mul, coeff_map, coeff_map]
    simpa only [U, coeff_mk, map_add, map_mul, map_natCast, show φ 5 = 1 by decide, one_mul,
      apply_ite φ, map_one, map_zero] using h
  have hl : l = E u - u * l := by
    ext n; rw [map_sub, hE, ← map_mul, coeff_map, coeff_map, coeff_map]
    have h : (terms n).2 = _ := congrArg Prod.snd (pr n)
    simp only [L, U, coeff_mk, h, map_sub, map_mul, map_natCast]
    rw [pr]
  have eu : E u = u := by
    calc _ = E (X + E (u * l)) := congrArg E hu
      _ = u := by simp only [E, map_add, mul_add, derivative_X, mul_one]; exact (congrArg (X + ·) (hE2 _)).trans hu.symm
  rw [eu] at hl
  have el : E l = X := by
    rw [hl]; change X * _ = _; rw [map_sub, mul_sub]; exact (congrArg (· - E (u * l)) eu).trans (sub_eq_of_eq_add hu)
  have prod : E (u * l) = u * l + u * X := by
    have : E (u * l) = E u * l + u * E l := by simp only [E, Derivation.leibniz, smul_eq_mul]; ring
    rwa [eu, el] at this
  rw [prod] at hu
  have eq : l = X * (1 + u) := by linear_combination hl + hu
  rw [eq] at hl
  let F := series.map φ
  have hF : F = 1 + X * F ^ 2 := by
    have t : 1 + u = 1 + X * (1 + u) ^ 2 := by linear_combination -hl
    simpa only [F, series, map_add, map_one, u, U] using t
  have sq : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  intro n; rw [← ZMod.intCast_eq_one_iff_odd]; change F.coeff n = 1 ↔ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) hF
    cases n with
    | zero => exact iff_of_true (by simpa [coeff_one] using h) ⟨0, rfl⟩
    | succ n =>
      rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, sq, coeff_expand] at h
      rw [h]; constructor
      · intro hn; split at hn
        · obtain ⟨k, hk⟩ := (ih (n / 2) (by omega)).1 hn; exact ⟨k + 1, by rw [pow_succ]; omega⟩
        · simp at hn
      · rintro ⟨_ | k, hk⟩
        · simp at hk
        · rw [pow_succ] at hk; rw [if_pos (by omega)]; exact (ih (n / 2) (by omega)).2 ⟨k, by omega⟩

noncomputable def U : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).1
noncomputable def L : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).2

theorem terms_zero : terms 0 = (0, 0) := by rw [terms]; simp

theorem pr (n : ℕ) : terms n = (let s := (U * L).coeff n
    let u := (if n = 1 then 1 else 0) + 5 * (n : ℤ) * s
    (u, (n : ℤ) * u - s)) := by
  have htr : ((PowerSeries.mk fun k => if _h : k < n then (terms k).1 else 0) *
      (PowerSeries.mk fun k => if _h : k < n then (terms k).2 else 0)).coeff n = (U * L).coeff n := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ h => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h; simp only [U, L, coeff_mk]
    split <;> split <;> first | rfl | simp [show i = 0 by omega, terms_zero] | simp [show j = 0 by omega, terms_zero]
  cases n with
  | zero => simp [terms_zero, U, L]
  | succ k => conv_lhs => rw [terms]; rw [if_neg (by omega)]; dsimp only; rw [htr]

theorem pr1 (n : ℕ) : (terms n).1 = (if n = 1 then 1 else 0) + 5 * (n : ℤ) * (U * L).coeff n :=
  congrArg Prod.fst (pr n)

theorem pr2 (n : ℕ) : (terms n).2 = (n : ℤ) * (terms n).1 - (U * L).coeff n := by
  rw [pr1]; exact congrArg Prod.snd (pr n)

/-- The former edition's coefficients, as rationals. -/
noncomputable def c (n : ℕ) : ℚ := (series.coeff n : ℚ)

theorem c_eq (n : ℕ) : c n = (if n = 0 then 1 else 0) + ((terms n).1 : ℚ) := by
  simp [c, series, coeff_one]

noncomputable def Uq : PowerSeries ℚ := U.map (Int.castRingHom ℚ)
noncomputable def Lq : PowerSeries ℚ := L.map (Int.castRingHom ℚ)

theorem coeff_Lq (n : ℕ) : coeff n Lq = ((terms n).2 : ℚ) := by simp [Lq, L]

theorem mkc_eq : PowerSeries.mk c = 1 + Uq := by
  ext n; simp [c_eq, Uq, U, coeff_one]

theorem s_zero : (U * L).coeff 0 = 0 := by
  simp [U, L, terms_zero]

theorem s_one : (U * L).coeff 1 = 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, U, L, terms_zero]

theorem X_dC : X * derivative ℚ (PowerSeries.mk c) = PowerSeries.mk c * Lq := by
  ext n
  have hR : coeff n (PowerSeries.mk c * Lq) = (n : ℚ) * ((terms n).1 : ℚ) := by
    rw [mkc_eq, add_mul, one_mul, map_add, Uq, Lq, ← map_mul, coeff_map, coeff_map]
    rw [show coeff n L = (terms n).2 from by simp [L], pr2]; simp
  rw [hR]
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_mk, c_eq]; simp; ring

theorem coeff_inner (b : ℕ → ℚ) (j : ℕ) : coeff j (innerSeries b) =
    (if j = 1 then 1 else 0) + (if 2 ≤ j then (5 * (j : ℚ) ^ 2 - 1) * b j / (5 * (j : ℚ) ^ 2) else 0) := by
  simp [innerSeries, coeff_X]

theorem X_dinner : X * derivative ℚ (innerSeries c) = Lq := by
  ext n
  rw [coeff_Lq]
  rcases n with _ | m
  · simp [terms_zero]
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_inner, pr2, pr1]
    rcases m with _ | k
    · simp [s_one]
    · have hs := pr1 (k + 2)
      have hc : c (k + 2) = ((terms (k + 2)).1 : ℚ) := by rw [c_eq]; simp
      rw [if_neg (by omega), if_pos (by omega), hc, pr1 (k + 2), if_neg (by omega)]
      simp only [zero_add]
      push_cast
      field_simp
      ring

theorem X_ne : (X : PowerSeries ℚ) ≠ 0 := X_ne_zero

theorem C_ode : derivative ℚ (PowerSeries.mk c) = PowerSeries.mk c * derivative ℚ (innerSeries c) := by
  have h : X * derivative ℚ (PowerSeries.mk c) = X * (PowerSeries.mk c * derivative ℚ (innerSeries c)) := by
    rw [X_dC, ← X_dinner]; ring
  exact mul_left_cancel₀ X_ne h

theorem c_zero : c 0 = 1 := by simp [c_eq, terms_zero]

theorem hasSubst_inner (b : ℕ → ℚ) : HasSubst (innerSeries b) :=
  HasSubst.of_constantCoeff_zero' (by simp [innerSeries])

theorem E_ode (b : ℕ → ℚ) : derivative ℚ ((exp ℚ).subst (innerSeries b)) =
    (exp ℚ).subst (innerSeries b) * derivative ℚ (innerSeries b) := by
  rw [derivative_subst (hasSubst_inner b), derivative_exp]

theorem E_zero (b : ℕ → ℚ) : constantCoeff ((exp ℚ).subst (innerSeries b)) = 1 := by
  have hb := hasSubst_inner b
  have h1 : (exp ℚ).subst (innerSeries b) = (exp ℚ - 1).subst (innerSeries b) + 1 := by
    rw [subst_sub hb, ← coe_substAlgHom hb, map_one]; ring
  have h2 : MvPowerSeries.constantCoeff ((exp ℚ - 1).subst (innerSeries b)) = 0 :=
    constantCoeff_subst_eq_zero (by
      have h0 : constantCoeff (innerSeries b) = 0 := by simp [innerSeries]
      exact h0) _ (by simp [constantCoeff_exp])
  rw [h1, map_add]
  erw [h2]
  simp

/-- The linear equation Y' = Y * g with Y(0) = 1 has at most one solution. -/
theorem ode_unique (g Y Z : PowerSeries ℚ) (hY0 : constantCoeff Y = 1) (hZ0 : constantCoeff Z = 1)
    (hY : derivative ℚ Y = Y * g) (hZ : derivative ℚ Z = Z * g) : Y = Z := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · simp [hY0, hZ0]
    · have h1 := congrArg (coeff m) hY
      have h2 := congrArg (coeff m) hZ
      rw [coeff_derivative, coeff_mul] at h1 h2
      have hs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 Y * coeff p.2 g =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, coeff p.1 Z * coeff p.2 g := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.1 (by omega)]
      have : coeff (m + 1) Y * ((m : ℚ) + 1) = coeff (m + 1) Z * ((m : ℚ) + 1) := by
        rw [h1, h2, hs]
      exact mul_right_cancel₀ (by positivity) this

/-- A solution b of Y' = Y * (innerSeries b)' with b(0) = 1 is fixed coefficient by coefficient. -/
theorem seq_unique (b e : ℕ → ℚ) (hb0 : b 0 = 1) (he0 : e 0 = 1)
    (hb : derivative ℚ (PowerSeries.mk b) = PowerSeries.mk b * derivative ℚ (innerSeries b))
    (he : derivative ℚ (PowerSeries.mk e) = PowerSeries.mk e * derivative ℚ (innerSeries e)) :
    ∀ n, b n = e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rw [hb0, he0]
    · have h1 := congrArg (coeff m) hb
      have h2 := congrArg (coeff m) he
      rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (PowerSeries.mk b) * coeff j (derivative ℚ (innerSeries b))),
        Finset.sum_range_succ'] at h1
      rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (PowerSeries.mk e) * coeff j (derivative ℚ (innerSeries e))),
        Finset.sum_range_succ'] at h2
      have hs : ∑ k ∈ Finset.range m, coeff (k + 1) (PowerSeries.mk b) *
            coeff (m - (k + 1)) (derivative ℚ (innerSeries b)) =
          ∑ k ∈ Finset.range m, coeff (k + 1) (PowerSeries.mk e) *
            coeff (m - (k + 1)) (derivative ℚ (innerSeries e)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        simp only [coeff_mk, coeff_derivative, coeff_inner]
        rw [ih (k + 1) (by omega), ih (m - (k + 1) + 1) (by omega)]
      simp only [coeff_mk, coeff_derivative, coeff_inner, Nat.sub_zero, hb0, he0, one_mul] at h1 h2 hs
      rcases m with _ | k
      · simp at h1 h2
        linarith
      · rw [if_neg (by omega), if_pos (by omega)] at h1 h2
        rw [hs] at h1
        have hd : (b (k + 1 + 1) - e (k + 1 + 1)) * (((k + 1 : ℕ) : ℚ) + 1) =
            (5 * ((k + 1 + 1 : ℕ) : ℚ) ^ 2 - 1) * (b (k + 1 + 1) - e (k + 1 + 1)) /
              (5 * ((k + 1 + 1 : ℕ) : ℚ) ^ 2) * (((k + 1 : ℕ) : ℚ) + 1) := by
          linear_combination h1 - h2
        push_cast at hd
        field_simp at hd
        have h0 : b (k + 1 + 1) - e (k + 1 + 1) = 0 := by
          linear_combination hd
        linarith

theorem part_ii (b : ℕ → ℚ) : IsOgf b ↔ ∀ n : ℕ, b n = (series.coeff n : ℚ) := by
  constructor
  · intro h
    have hb0 : b 0 = 1 := by
      have := congrArg constantCoeff h
      rw [E_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_mk] at this
      exact this
    have hb : derivative ℚ (PowerSeries.mk b) = PowerSeries.mk b * derivative ℚ (innerSeries b) := by
      rw [IsOgf] at h; rw [h]; exact E_ode b
    exact seq_unique b c hb0 c_zero hb C_ode
  · intro h
    have hbc : b = c := funext h
    subst hbc
    exact ode_unique (derivative ℚ (innerSeries c)) _ _
      (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, c_zero]) (E_zero c) C_ode (E_ode c)

end OMA.P_oeis_a397345_c2

open OMA.P_oeis_a397345_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397345_c2.main := by
  refine ⟨part_i, part_ii, fun b hb n => ?_⟩
  rw [← part_i n, (part_ii b).1 hb n]
  constructor
  · rintro ⟨z, hz, hodd⟩
    rw [Int.cast_inj.1 hz]; exact hodd
  · intro h; exact ⟨_, rfl, h⟩
