import OMAStatements.S_mo_290990_c2
import Mathlib

open OMA.S_mo_290990_c2

namespace P290990

section FF
open Finset
variable {F : Type} [Field F] [Fintype F]

/-- Number of `n`-th roots of `a` through a character of order `n`. -/
lemma card_roots (χ : MulChar F ℂ) {n : ℕ} (hn : 0 < n) (hχ : orderOf χ = n) {a : F} (ha : a ≠ 0) :
    (Nat.card {x : F // x ^ n = a} : ℂ) = ∑ i ∈ range n, χ a ^ i := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcyc := orderOf_eq_card_of_forall_mem_zpowers hg
  have hdvd : n ∣ Fintype.card F - 1 := hχ ▸ χ.orderOf_dvd_card_sub_one
  have hcardu : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units]
  have hpos : 0 < Nat.card Fˣ := Nat.card_pos
  obtain ⟨c, hc⟩ := hdvd
  have hprim : IsPrimitiveRoot ((g : F) ^ c) n := by
    have h1 : IsPrimitiveRoot (g : F) (Nat.card Fˣ) := by
      rw [IsPrimitiveRoot.coe_units_iff, ← hcyc]; exact IsPrimitiveRoot.orderOf g
    exact h1.pow hpos (by rw [hcardu, hc, mul_comm])
  have hcount : Nat.card {x : F // x ^ n = a} = if ∃ α, α ^ n = a then n else 0 := by
    have hh := hprim.card_nthRoots a
    rw [← Multiset.toFinset_card_of_nodup (hprim.nthRoots_nodup ha)] at hh
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Eq.trans ?_ (hh.trans (by congr))
    congr 1
    ext x
    simp [Polynomial.mem_nthRoots hn]
  have hpow : (χ a) ^ n = 1 := by
    rw [← MulChar.pow_apply' χ hn.ne', ← hχ, pow_orderOf_eq_one, MulChar.one_apply ha.isUnit]
  rw [hcount]
  by_cases h1 : χ a = 1
  · rw [if_pos, h1]
    · simp
    · obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 a ha)))
      have hk' : (g : F) ^ k = a := by
        have := congrArg Units.val hk
        simpa using this
      have : χ ^ k = 1 := by
        rw [MulChar.eq_iff hg, MulChar.pow_apply_coe, MulChar.one_apply g.isUnit, ← map_pow, hk', h1]
      obtain ⟨d, hd⟩ := hχ ▸ orderOf_dvd_of_pow_eq_one this
      exact ⟨(g : F) ^ d, by rw [← hk', hd, ← pow_mul, mul_comm]⟩
  · rw [if_neg, geom_sum_eq h1, hpow]
    · simp
    · rintro ⟨x, rfl⟩
      apply h1
      have hx : x ≠ 0 := by rintro rfl; exact ha (zero_pow hn.ne')
      rw [map_pow, ← MulChar.pow_apply' χ hn.ne', ← hχ, pow_orderOf_eq_one,
        MulChar.one_apply hx.isUnit]

lemma sq_order {χ : MulChar F ℂ} (hχ : orderOf χ = 4) : orderOf (χ ^ 2) = 2 := by
  rw [orderOf_pow, hχ]; rfl

lemma card_two {χ : MulChar F ℂ} (hχ : orderOf χ = 4) (b : F) :
    (Nat.card {y : F // y ^ 2 = b} : ℂ) = 1 + (χ ^ 2) b := by
  by_cases hb : b = 0
  · subst hb
    simp [MulChar.map_zero]
  · rw [card_roots (χ ^ 2) two_pos (sq_order hχ) hb]
    simp [add_comm]

lemma card_four {χ : MulChar F ℂ} (hχ : orderOf χ = 4) (a : F) :
    (Nat.card {x : F // x ^ 4 = a} : ℂ) = 1 + χ a + (χ ^ 2) a + (χ ^ 3) a := by
  by_cases ha : a = 0
  · subst ha
    simp [MulChar.map_zero]
  · rw [card_roots χ (by norm_num) hχ ha, MulChar.pow_apply' χ two_ne_zero,
      MulChar.pow_apply' χ three_ne_zero]
    simp [sum_range_succ]

lemma jac_self {χ : MulChar F ℂ} (hχ : orderOf χ = 4) : jacobiSum (χ ^ 2) (χ ^ 2) = -1 := by
  have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hinv : (χ ^ 2)⁻¹ = χ ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, h4]
  have hne : χ ^ 2 ≠ 1 := by
    intro h; have := sq_order hχ; rw [h, orderOf_one] at this; omega
  have := jacobiSum_nontrivial_inv hne
  rw [hinv] at this
  rw [this, MulChar.pow_apply' χ two_ne_zero, ← map_pow]
  simp

lemma count {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    (Nat.card {z : F × F // z.2 ^ 2 = 1 - z.1 ^ 4} : ℂ) =
      Fintype.card F - 1 + jacobiSum χ (χ ^ 2) + jacobiSum (χ ^ 3) (χ ^ 2) := by
  classical
  have hne : χ ^ 2 ≠ 1 := by
    intro h; have := sq_order hχ; rw [h, orderOf_one] at this; omega
  have e : {z : F × F // z.2 ^ 2 = 1 - z.1 ^ 4} ≃ Σ x : F, {y : F // y ^ 2 = 1 - x ^ 4} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
      invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e2 : ∀ G : F → ℂ, ∑ x : F, G (x ^ 4) = ∑ a : F, (Nat.card {x : F // x ^ 4 = a} : ℂ) * G a := by
    intro G
    rw [← Finset.sum_fiberwise (s := univ) (g := fun x : F => x ^ 4)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => G a) (fun x hx => by rw [(mem_filter.1 hx).2]),
      Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : ∑ a : F, (χ ^ 2) (1 - a) = 0 := by
    rw [← MulChar.sum_eq_zero_of_ne_one hne]
    exact (Equiv.subLeft (1 : F)).sum_comp (fun a => (χ ^ 2) a)
  rw [Nat.card_congr e, Nat.card_sigma]
  push_cast
  simp only [card_two hχ, sum_add_distrib]
  rw [e2 (fun a => (χ ^ 2) (1 - a))]
  simp only [card_four hχ, add_mul, sum_add_distrib, one_mul, h0]
  have h1 := jac_self hχ
  simp only [jacobiSum] at h1 ⊢
  rw [h1]
  simp
  ring

lemma quot_eq {χ : MulChar F ℂ} {ψ : AddChar F ℂ} (hχ : orderOf χ = 4) (hψ : ψ.IsPrimitive) :
    gaussQuot χ ψ = jacobiSum χ (χ ^ 2) := by
  have h3 : χ * χ ^ 2 ≠ 1 := by
    rw [← pow_succ']
    exact pow_ne_one_of_lt_orderOf (by norm_num) (by omega)
  rw [jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum (by simp) h3 hψ, gaussQuot, ← pow_succ']

lemma conj_eq {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    starRingEnd ℂ (jacobiSum χ (χ ^ 2)) = jacobiSum (χ ^ 3) (χ ^ 2) := by
  have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have e1 : χ⁻¹ = χ ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', h4]
  have e2 : (χ ^ 2)⁻¹ = χ ^ 2 := by rw [inv_eq_iff_mul_eq_one, ← pow_add, h4]
  nth_rewrite 2 [← e2]
  rw [← e1]
  simp only [jacobiSum, map_sum, map_mul, ← MulChar.star_apply']
  rfl

lemma norm_sq {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    ‖jacobiSum χ (χ ^ 2)‖ ^ 2 = Fintype.card F := by
  have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have e1 : χ⁻¹ = χ ^ 3 := by rw [inv_eq_iff_mul_eq_one, ← pow_succ', h4]
  have e2 : (χ ^ 2)⁻¹ = χ ^ 2 := by rw [inv_eq_iff_mul_eq_one, ← pow_add, h4]
  have hne : ∀ k, k ≠ 0 → k < 4 → χ ^ k ≠ 1 := fun k h0 hk =>
    pow_ne_one_of_lt_orderOf h0 (by omega)
  have hchar : ringChar ℂ ≠ ringChar F := by
    rw [ringChar.eq_zero]
    exact (CharP.ringChar_ne_zero_of_finite F).symm
  have := jacobiSum_mul_jacobiSum_inv hchar (χ := χ) (φ := χ ^ 2)
    (by simpa using hne 1 (by norm_num) (by norm_num)) (hne 2 (by norm_num) (by norm_num))
    (by rw [← pow_succ']; exact hne 3 (by norm_num) (by norm_num))
  rw [e1, e2, ← conj_eq hχ, Complex.mul_conj, Complex.normSq_eq_norm_sq] at this
  exact_mod_cast this

lemma exist (h : Fintype.card F % 4 = 1) :
    ∃ (χ : MulChar F ℂ) (ψ : AddChar F ℂ), orderOf χ = 4 ∧ ψ.IsPrimitive := by
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf F (n := 4) (R := ℂ) (by omega)
    (Complex.isPrimitiveRoot_exp 4 (by norm_num))
  exact ⟨χ, AddChar.FiniteField.primitiveChar_to_Complex F, hχ,
    AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F⟩

end FF

open MeasureTheory Set in
lemma period : (∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 4)) =
      1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4)) := by
  have hb := ProbabilityTheory.beta_eq_betaIntegralReal (1/4) (1/2) (by norm_num) (by norm_num)
  rw [ProbabilityTheory.beta, show (1/4 + 1/2 : ℝ) = 3/4 by norm_num] at hb
  have hr : (Complex.betaIntegral ((1/4 : ℝ) : ℂ) ((1/2 : ℝ) : ℂ)) =
      ((∫ x in (0:ℝ)..1, x ^ (-(3/4) : ℝ) * (1 - x) ^ (-(1/2) : ℝ) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    congr 2 <;> push_cast <;> norm_num
  rw [hr, Complex.ofReal_re] at hb
  rw [hb, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hsub := integral_comp_rpow_Ioi_of_pos (p := 4)
    (g := (Ioo (0:ℝ) 1).indicator fun x : ℝ => x ^ (-(3/4) : ℝ) * (1 - x) ^ (-(1/2) : ℝ)) (by norm_num)
  have hI : Ioi (0:ℝ) ∩ Ioo 0 1 = Ioo 0 1 := inter_eq_right.2 fun x hx => hx.1
  rw [setIntegral_indicator measurableSet_Ioo, hI] at hsub
  rw [← hsub]
  have : ∀ x ∈ Ioi (0:ℝ), (4 * x ^ ((4:ℝ) - 1)) • (Ioo (0:ℝ) 1).indicator
      (fun x : ℝ => x ^ (-(3/4) : ℝ) * (1 - x) ^ (-(1/2) : ℝ)) (x ^ (4:ℝ)) =
      (Ioo (0:ℝ) 1).indicator (fun x : ℝ => 4 * (1 / √(1 - x ^ 4))) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have e4 : x ^ (4:ℝ) = x ^ (4:ℕ) := by exact_mod_cast Real.rpow_natCast x 4
    by_cases h1 : x < 1
    · have h2 : x ^ (4:ℕ) < 1 := pow_lt_one₀ hx0.le h1 (by norm_num)
      rw [indicator_of_mem (show x ∈ Ioo (0:ℝ) 1 from ⟨hx0, h1⟩),
        indicator_of_mem (show x ^ (4:ℝ) ∈ Ioo (0:ℝ) 1 from ⟨by positivity, by rw [e4]; exact h2⟩)]
      rw [← Real.rpow_mul hx0.le, e4, Real.sqrt_eq_rpow, smul_eq_mul, mul_assoc, ← mul_assoc (x ^ _),
        ← Real.rpow_add hx0, Real.rpow_neg (by linarith)]
      norm_num
    · have hA : x ∉ Ioo (0:ℝ) 1 := fun h => h1 h.2
      have hB : x ^ (4:ℝ) ∉ Ioo (0:ℝ) 1 := by
        rintro ⟨-, h⟩
        rw [e4] at h
        exact absurd h (not_lt.2 (one_le_pow₀ (not_lt.1 h1)))
      rw [indicator_of_notMem hA, indicator_of_notMem hB, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi this, setIntegral_indicator measurableSet_Ioo, hI,
    integral_const_mul]
  ring

lemma gamma_form : 1 / 4 * (Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4)) =
    Real.Gamma (1 / 4) ^ 2 / (4 * √(2 * Real.pi)) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/4)
  rw [show (1 - 1/4 : ℝ) = 3/4 by norm_num, show Real.pi * (1/4) = Real.pi / 4 by ring,
    Real.sin_pi_div_four] at h
  have h3 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : √2 * √2 = (2:ℝ) := Real.mul_self_sqrt (by norm_num)
  have hp : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hs2 : 0 < √(2:ℝ) := by positivity
  have hsp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h' : Real.Gamma (1/4) * Real.Gamma (3/4) = √2 * Real.pi := by
    rw [h]; field_simp; linarith
  rw [Real.Gamma_one_half_eq, Real.sqrt_mul (by norm_num)]
  rw [mul_div_assoc', div_eq_div_iff h3.ne' (by positivity)]
  linear_combination (-Real.Gamma (1/4)) * h' + Real.Gamma (1/4) * √2 * hp

end P290990

open P290990 in
theorem OMA.solution : type_of% @OMA.S_mo_290990_c2.main := by
  refine ⟨fun F _ _ => ⟨exist, fun χ ψ hχ hψ => ?_⟩, period, period.trans gamma_form⟩
  rw [quot_eq hχ hψ, conj_eq hχ]
  exact ⟨count hχ, norm_sq hχ⟩
