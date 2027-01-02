import OMAStatements.S_mo_126277_c2
import Mathlib

open UpperHalfPlane Filter Topology Matrix

namespace OMA.S_mo_126277_c2

theorem mul_row {R : Type} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R) (j : Fin 2) :
    (A * B) 1 j = A 1 0 * B 0 j + A 1 1 * B 1 j := by
  rw [show ((A * B : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = A.1 * B.1 from rfl,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem inv00 {R : Type} [CommRing R] (B : SpecialLinearGroup (Fin 2) R) : B⁻¹ 0 0 = B 1 1 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl

theorem inv10 {R : Type} [CommRing R] (B : SpecialLinearGroup (Fin 2) R) : B⁻¹ 1 0 = -B 1 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]; rfl

theorem summand_inv (k : ℕ) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ) (hh : IsSection k h)
    (p : SpecialLinearGroup (Fin 2) ℚ) (hp : p ∈ P) (γ : SpecialLinearGroup (Fin 2) ℚ) (z : ℍ) :
    summand k h (p * γ) z = summand k h γ z := by
  have h0 : p 1 0 = 0 := hp
  have hd : p 1 1 ≠ 0 := by
    intro h1
    have := p.det_coe
    rw [Matrix.det_fin_two] at this
    simp [h0, h1] at this
  have hd' : ((p 1 1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hd
  unfold summand
  rw [hh.1 p hp γ]
  have e : ∀ j, (p * γ) 1 j = p 1 1 * γ 1 j := by
    intro j
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0]
  rw [e, e]
  push_cast
  rw [show ((p 1 1 : ℚ) : ℂ) * (γ 1 0 : ℚ) * (z : ℂ) + (p 1 1 : ℚ) * (γ 1 1 : ℚ) =
    (p 1 1 : ℚ) * ((γ 1 0 : ℚ) * (z : ℂ) + (γ 1 1 : ℚ)) by ring, mul_zpow, _root_.zpow_neg, zpow_natCast]
  field_simp

theorem exists_int (γ : SpecialLinearGroup (Fin 2) ℚ) :
    ∃ γ₀ : SpecialLinearGroup (Fin 2) ℤ, γ * (toRat γ₀)⁻¹ ∈ P := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hc := Rat.num_div_den (γ 1 0)
  have hd := Rat.num_div_den (γ 1 1)
  have hcd : ((γ 1 0).den : ℚ) ≠ 0 := by exact_mod_cast (γ 1 0).den_nz
  have hdd : ((γ 1 1).den : ℚ) ≠ 0 := by exact_mod_cast (γ 1 1).den_nz
  set a : ℤ := (γ 1 0).num * (γ 1 1).den with ha
  set b : ℤ := (γ 1 1).num * (γ 1 0).den with hb
  have hg : 0 < Int.gcd a b := by
    rw [Int.gcd_pos_iff]
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h3 : γ 1 0 = 0 := by
      have : (γ 1 0).num = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · exact absurd h (by exact_mod_cast (γ 1 1).den_nz)
      exact Rat.num_eq_zero.1 this
    have h4 : γ 1 1 = 0 := by
      have : (γ 1 1).num = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · exact absurd h (by exact_mod_cast (γ 1 0).den_nz)
      exact Rat.num_eq_zero.1 this
    rw [h3, h4] at hdet
    simp at hdet
  obtain ⟨m, n, hmn, hm, hn⟩ := Int.exists_gcd_one hg
  obtain ⟨γ₀, hγ⟩ := (Int.isCoprime_iff_gcd_eq_one.2 hmn).exists_SL2_row 1
  refine ⟨γ₀, ?_⟩
  change (γ * (toRat γ₀)⁻¹) 1 0 = 0
  have e1 : (γ * (toRat γ₀)⁻¹) 1 0 = γ 1 0 * n - γ 1 1 * m := by
    have h0 : γ₀ 1 0 = m := hγ.1
    have h1 : γ₀ 1 1 = n := hγ.2
    rw [mul_row, inv00, inv10]
    simp [toRat, h0, h1]
    ring
  rw [e1]
  have hg' : (Int.gcd a b : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hm' : ((γ 1 0).num * (γ 1 1).den : ℚ) = m * (Int.gcd a b : ℚ) := by exact_mod_cast hm
  have hn' : ((γ 1 1).num * (γ 1 0).den : ℚ) = n * (Int.gcd a b : ℚ) := by exact_mod_cast hn
  rw [← hc, ← hd]
  field_simp
  apply mul_left_cancel₀ hg'
  linear_combination (-(γ 1 1).den * (γ 1 0).num : ℚ) * hn' + ((γ 1 0).den * (γ 1 1).num : ℚ) * hm'

theorem exists_rep (c : Cosets) :
    ∃ γ₀ : SpecialLinearGroup (Fin 2) ℤ, Quotient.mk _ (toRat γ₀) = c := by
  obtain ⟨γ₀, h⟩ := exists_int c.out
  refine ⟨γ₀, ?_⟩
  rw [← Quotient.out_eq c]
  exact Quotient.sound (QuotientGroup.rightRel_apply.2 h)

/-- An integral representative of a class. -/
noncomputable def rep (c : Cosets) : SpecialLinearGroup (Fin 2) ℤ := (exists_rep c).choose

theorem rep_spec (c : Cosets) : Quotient.mk _ (toRat (rep c)) = c := (exists_rep c).choose_spec

theorem summand_congr (k : ℕ) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ) (hh : IsSection k h)
    (a b : SpecialLinearGroup (Fin 2) ℚ)
    (hab : (Quotient.mk _ a : Cosets) = Quotient.mk _ b) (z : ℍ) :
    summand k h a z = summand k h b z := by
  have h1 := QuotientGroup.rightRel_apply.1 (Quotient.exact hab)
  have := summand_inv k h hh _ h1 a z
  rw [inv_mul_cancel_right] at this
  exact this.symm

/-- The bottom row of the representative times an integral matrix. -/
noncomputable def row (γ : SpecialLinearGroup (Fin 2) ℤ) (c : Cosets) : Fin 2 → ℤ :=
  fun j => (rep c * γ) 1 j

theorem row_inj (γ : SpecialLinearGroup (Fin 2) ℤ) : Function.Injective (row γ) := by
  intro c d hcd
  rw [← rep_spec c, ← rep_spec d]
  refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
  change (toRat (rep d) * (toRat (rep c))⁻¹) 1 0 = 0
  have e : toRat (rep d) * (toRat (rep c))⁻¹ = toRat ((rep d * γ) * (rep c * γ)⁻¹) := by
    simp only [toRat, map_mul, map_inv]; group
  have h0 : (rep d * γ) 1 0 = (rep c * γ) 1 0 := (congrFun hcd 0).symm
  have h1 : (rep d * γ) 1 1 = (rep c * γ) 1 1 := (congrFun hcd 1).symm
  rw [e]
  have : ((rep d * γ) * (rep c * γ)⁻¹) 1 0 = 0 := by
    generalize rep d * γ = A at *
    generalize rep c * γ = B at *
    rw [mul_row, inv00, inv10, h0, h1]
    ring
  simp only [toRat, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [this]; simp

theorem row_ne (γ : SpecialLinearGroup (Fin 2) ℤ) (c : Cosets) : row γ c ≠ 0 := by
  intro h
  have h0 : (rep c * γ) 1 0 = 0 := congrFun h 0
  have h1 : (rep c * γ) 1 1 = 0 := congrFun h 1
  have := (rep c * γ).det_coe
  rw [Matrix.det_fin_two, h0, h1] at this
  simp at this

theorem summand_smul (k : ℕ) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ) (hh : IsSection k h)
    (γ : SpecialLinearGroup (Fin 2) ℤ) (c : Cosets) (z : ℍ) :
    denom γ z ^ (-(k : ℤ)) * summand k h c.out (γ • z) =
      h (toRat (rep c)) * ((row γ c 0 : ℂ) * z + row γ c 1) ^ (-(k : ℤ)) := by
  rw [summand_congr k h hh c.out (toRat (rep c)) (by rw [rep_spec]; exact Quotient.out_eq c)]
  have e : ((((toRat (rep c)) 1 0 : ℚ) : ℂ) * ((γ • z : ℍ) : ℂ) + (((toRat (rep c)) 1 1 : ℚ) : ℂ)) ^
      (-(k : ℤ)) = EisensteinSeries.eisSummand k (fun j => rep c 1 j) (γ • z) := by
    simp [EisensteinSeries.eisSummand, toRat]
  have e2 : (fun j => rep c 1 j) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = row γ c := by
    ext j
    simp [row, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  unfold summand
  rw [e, EisensteinSeries.eisSummand_SL2_apply, e2, EisensteinSeries.eisSummand]
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  rw [_root_.zpow_neg]
  field_simp

theorem term_bound (k : ℕ) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ) (C : ℝ)
    (hC : ∀ γ, ‖h (toRat γ)‖ ≤ C) (γ : SpecialLinearGroup (Fin 2) ℤ) (c : Cosets) (z : ℍ) :
    ‖h (toRat (rep c)) * ((row γ c 0 : ℂ) * z + row γ c 1) ^ (-(k : ℤ))‖ ≤
      C * (EisensteinSeries.r z ^ (-(k : ℝ)) * ‖row γ c‖ ^ (-(k : ℝ))) := by
  rw [norm_mul, norm_zpow]
  refine mul_le_mul (hC _) ?_ (by positivity) ((norm_nonneg _).trans (hC 1))
  have := EisensteinSeries.summand_bound z (k := (k : ℝ)) (by positivity) (row γ c)
  rw [← Real.rpow_intCast]
  simpa using this

theorem summable_row (k : ℕ) (hk : 3 ≤ k) (γ : SpecialLinearGroup (Fin 2) ℤ) :
    Summable fun c : Cosets => ‖row γ c‖ ^ (-(k : ℝ)) :=
  (EisensteinSeries.summable_one_div_norm_rpow (k := (k : ℝ))
    (by have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)).comp_injective (row_inj γ)

theorem conv (k : ℕ) (hk : 3 ≤ k) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ) (hh : IsSection k h)
    (z : ℍ) : Summable fun c : Cosets => ‖summand k h c.out z‖ := by
  obtain ⟨C, hC⟩ := hh.2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_)
    (((summable_row k hk 1).mul_left (EisensteinSeries.r z ^ (-(k : ℝ)))).mul_left C)
  have e := summand_smul k h hh 1 c z
  have h1 : denom (1 : SpecialLinearGroup (Fin 2) ℤ) z = 1 := by simp [denom]
  rw [h1, _root_.one_zpow, one_mul, one_smul] at e
  rw [e]
  exact term_bound k h C hC 1 c z

theorem term_lim (k : ℕ) (hk : 3 ≤ k) (m n : ℤ) (hm : m ≠ 0) :
    Tendsto (fun t : ℝ => ((m : ℂ) * (vertical t : ℂ) + n) ^ (-(k : ℤ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => (t ^ k)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by omega)).inv_tendsto_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hv : (vertical t : ℂ) = Complex.I * t := by simp [vertical, ht]
  rw [norm_zpow, _root_.zpow_neg, zpow_natCast]
  have hb : t ≤ ‖(m : ℂ) * (vertical t : ℂ) + n‖ := by
    have h1 := Complex.abs_im_le_norm ((m : ℂ) * (vertical t : ℂ) + n)
    have h2 : ((m : ℂ) * (vertical t : ℂ) + n).im = m * t := by rw [hv]; simp
    rw [h2, abs_mul, abs_of_pos ht] at h1
    have h3 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    nlinarith
  gcongr

theorem const_term (k : ℕ) (hk : 3 ≤ k) (h : SpecialLinearGroup (Fin 2) ℚ → ℂ)
    (hh : IsSection k h) (γ₀ : SpecialLinearGroup (Fin 2) ℤ) :
    Tendsto (fun t : ℝ => denom (γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) (vertical t) ^ (-(k : ℤ)) *
        eisenstein k h (γ₀⁻¹ • vertical t)) atTop (𝓝 (h (toRat γ₀))) := by
  classical
  obtain ⟨C, hC⟩ := hh.2
  set c₀ : Cosets := Quotient.mk _ (toRat γ₀) with hc₀
  have e : (fun t : ℝ => denom (γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) (vertical t) ^ (-(k : ℤ)) *
        eisenstein k h (γ₀⁻¹ • vertical t)) = fun t : ℝ => ∑' c : Cosets,
      h (toRat (rep c)) *
        ((row γ₀⁻¹ c 0 : ℂ) * (vertical t : ℂ) + row γ₀⁻¹ c 1) ^ (-(k : ℤ)) := by
    ext t
    rw [eisenstein, ← tsum_mul_left]
    exact tsum_congr fun c => summand_smul k h hh γ₀⁻¹ c _
  rw [e, show h (toRat γ₀) = ∑' c : Cosets, if c = c₀ then h (toRat γ₀) else 0 by
    rw [tsum_ite_eq]]
  refine tendsto_tsum_of_dominated_convergence
    (((summable_row k hk γ₀⁻¹).mul_left
      (EisensteinSeries.r UpperHalfPlane.I ^ (-(k : ℝ)))).mul_left C) ?_ ?_
  · intro c
    by_cases hm : row γ₀⁻¹ c 0 = 0
    · have hc : c = c₀ := by
        rw [← rep_spec c, hc₀]
        symm
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
        change (toRat (rep c) * (toRat γ₀)⁻¹) 1 0 = 0
        have e3 : toRat (rep c) * (toRat γ₀)⁻¹ = toRat (rep c * γ₀⁻¹) := by
          simp only [toRat, map_mul, map_inv]
        rw [e3]
        simp only [toRat, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply]
        rw [show (rep c * γ₀⁻¹) 1 0 = 0 from hm]; simp
      rw [if_pos hc]
      refine tendsto_const_nhds.congr fun t => ?_
      have e4 := summand_congr k h hh (toRat (rep c)) (toRat γ₀) (by rw [rep_spec, hc]) (γ₀⁻¹ • vertical t)
      have e5 := summand_smul k h hh γ₀⁻¹ c (vertical t)
      rw [← e5, summand_congr k h hh c.out (toRat γ₀) ((Quotient.out_eq c).trans hc)]
      have e6 : (((toRat γ₀) 1 0 : ℚ) : ℂ) * (((γ₀⁻¹ • vertical t : ℍ)) : ℂ) + (((toRat γ₀) 1 1 : ℚ) : ℂ)
          = denom γ₀ ((γ₀⁻¹ • vertical t : ℍ) : ℂ) := by
        simp [denom, toRat]
      have e7 : denom (γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) (vertical t) * denom γ₀ ((γ₀⁻¹ • vertical t : ℍ) : ℂ) = 1 := by
        have h8 := EisensteinSeries.eisSummand_SL2_apply (-1) (fun j => γ₀ 1 j) γ₀⁻¹ (vertical t)
        have h9 : (fun j => γ₀ 1 j) ᵥ* ((γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) :
            Matrix (Fin 2) (Fin 2) ℤ) = ![0, 1] := by
          have h10 : ∀ j, (γ₀ * γ₀⁻¹) 1 j = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
            intro j; rw [mul_inv_cancel]; rfl
          ext j
          have := h10 j
          rw [mul_row] at this
          have h12 : ((fun j => γ₀ 1 j) ᵥ* ((γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) :
              Matrix (Fin 2) (Fin 2) ℤ)) j = γ₀ 1 0 * γ₀⁻¹ 0 j + γ₀ 1 1 * γ₀⁻¹ 1 j := by
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          rw [h12, this]
          fin_cases j <;> rfl
        rw [h9] at h8
        have hd : denom (γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) (vertical t) ≠ 0 := denom_ne_zero _ _
        have h11 : denom γ₀ ((γ₀⁻¹ • vertical t : ℍ) : ℂ) = (denom (γ₀⁻¹ : SpecialLinearGroup (Fin 2) ℤ) (vertical t))⁻¹ := by
          simpa [EisensteinSeries.eisSummand, denom] using h8
        rw [h11, mul_inv_cancel₀ hd]
      rw [summand, e6, mul_left_comm, ← mul_zpow, e7, _root_.one_zpow, mul_one]
    · have hc : c ≠ c₀ := by
        intro hc
        apply hm
        have h1 := QuotientGroup.rightRel_apply.1 (Quotient.exact ((rep_spec c).trans hc).symm)
        have h2 : (toRat (rep c) * (toRat γ₀)⁻¹) 1 0 = 0 := h1
        have e3 : toRat (rep c) * (toRat γ₀)⁻¹ = toRat (rep c * γ₀⁻¹) := by
          simp only [toRat, map_mul, map_inv]
        rw [e3] at h2
        simp only [toRat, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
          Matrix.map_apply] at h2
        exact Int.cast_injective (α := ℚ) (h2.trans Int.cast_zero.symm)
      rw [if_neg hc]
      simpa using (term_lim k hk _ (row γ₀⁻¹ c 1) hm).const_mul (h (toRat (rep c)))
  · filter_upwards [eventually_ge_atTop 1] with t ht c
    refine (term_bound k h C hC γ₀⁻¹ c (vertical t)).trans ?_
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
    have hr : EisensteinSeries.r UpperHalfPlane.I ≤ EisensteinSeries.r (vertical t) := by
      refine EisensteinSeries.r_lower_bound_on_verticalStrip (A := 0) (B := 1) (vertical t) one_pos ?_
      have ht0 : 0 < t := by linarith
      rw [mem_verticalStrip_iff]
      constructor
      · simp [vertical, ht0, UpperHalfPlane.re]
      · simpa [vertical, ht0, UpperHalfPlane.im] using ht
    have h5 := Real.rpow_le_rpow_of_nonpos (EisensteinSeries.r_pos UpperHalfPlane.I) hr
      (z := -(k : ℝ)) (by simp)
    gcongr

end OMA.S_mo_126277_c2

open OMA.S_mo_126277_c2

theorem OMA.solution : type_of% @OMA.S_mo_126277_c2.main := by
  intro k hk h hh
  refine ⟨⟨fun p hp γ z => summand_inv k h hh p hp γ z, conv k hk h hh⟩,
    const_term k hk h hh, fun h0 γ => ?_, fun h0 z => ?_⟩
  · obtain ⟨γ₀, hγ⟩ := exists_int γ
    have h1 := const_term k hk h hh γ₀
    simp only [h0, mul_zero] at h1
    have h2 : h (toRat γ₀) = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h3 := hh.1 _ hγ (toRat γ₀)
    rwa [inv_mul_cancel_right, h2, mul_zero] at h3
  · simp [eisenstein, summand, h0]
