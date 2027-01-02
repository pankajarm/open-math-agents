import OMAStatements.S_mo_455306_c2
import Mathlib

namespace P455306
open OMA.S_mo_455306_c2

variable {N : ℕ}

lemma log_c0 (χ : DirichletCharacter ℂ N) : PowerSeries.constantCoeff (logSeries χ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [logSeries]

lemma log_c1 (χ : DirichletCharacter ℂ N) : PowerSeries.coeff 1 (logSeries χ) = 1 := by
  simp [logSeries]

lemma existsUnique (χ : DirichletCharacter ℂ N) : ∃! F, IsFormalGroupOf χ F := by
  have hu : IsUnit (PowerSeries.coeff 1 (logSeries χ)) := by rw [log_c1]; exact isUnit_one
  have h0 := log_c0 χ
  set f := logSeries χ with hf
  set k := f.substInvOfIsUnit hu with hk
  have hk0 : PowerSeries.constantCoeff k = 0 := PowerSeries.constantCoeff_substInvOfIsUnit f hu
  have r1 : f.subst k = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_right f h0 hu
  have r2 : k.subst f = PowerSeries.X := PowerSeries.subst_substInvOfIsUnit_left f h0 hu
  set G : MvPowerSeries (Fin 2) ℂ := PowerSeries.subst (MvPowerSeries.X 0) f +
    PowerSeries.subst (MvPowerSeries.X 1) f with hG
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by
    rw [hG, map_add, PowerSeries.constantCoeff_subst_eq_zero (by simp) f h0,
      PowerSeries.constantCoeff_subst_eq_zero (by simp) f h0, add_zero]
  have sG := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have sk : PowerSeries.HasSubst k := PowerSeries.HasSubst.of_constantCoeff_zero' hk0
  have sf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  refine ⟨PowerSeries.subst G k, ⟨PowerSeries.constantCoeff_subst_eq_zero hG0 k hk0, ?_⟩, ?_⟩
  · rw [← PowerSeries.subst_comp_subst_apply sk sG, r1, PowerSeries.subst_X sG]
  · rintro F ⟨hF0, hF⟩
    have sF := PowerSeries.HasSubst.of_constantCoeff_zero hF0
    have h1 : PowerSeries.subst G k = PowerSeries.subst (PowerSeries.subst F f) k := by
      rw [hF]
    rw [h1, ← PowerSeries.subst_comp_subst_apply sf sF, r2, PowerSeries.subst_X sF]

/-- restriction to the diagonal -/
lemma diag (χ : DirichletCharacter ℂ N) (F : MvPowerSeries (Fin 2) ℂ) (h : IsFormalGroupOf χ F)
    (hi : HasIntegralCoeffs F) : ∃ g : PowerSeries ℂ, PowerSeries.constantCoeff g = 0 ∧
      (∀ n, IsIntegral ℤ (PowerSeries.coeff n g)) ∧
      PowerSeries.subst g (logSeries χ) = logSeries χ + logSeries χ := by
  have sX : MvPowerSeries.HasSubst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => PowerSeries.constantCoeff_X
  have sF : MvPowerSeries.HasSubst (fun _ : Unit => F) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => h.1
  have sx : ∀ i : Fin 2, MvPowerSeries.HasSubst
      (fun _ : Unit => (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℂ)) := fun i =>
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  let g : PowerSeries ℂ := MvPowerSeries.subst (fun _ : Fin 2 => (PowerSeries.X : PowerSeries ℂ)) F
  refine ⟨g, MvPowerSeries.constantCoeff_subst_eq_zero sX
    (fun _ => PowerSeries.constantCoeff_X) h.1, ?_, ?_⟩
  · intro n
    have := MvPowerSeries.coeff_subst sX F (Finsupp.single () n)
    change PowerSeries.coeff n g = _ at this
    rw [this]
    refine finsum_induction (IsIntegral ℤ) isIntegral_zero (fun _ _ => IsIntegral.add) fun d => ?_
    refine (hi d).mul ?_
    have e : (d.prod fun _ e => (PowerSeries.X : PowerSeries ℂ) ^ e)
        = PowerSeries.X ^ (d.sum fun _ e => e) := by
      rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [e]
    change IsIntegral ℤ (PowerSeries.coeff n _)
    rw [PowerSeries.coeff_X_pow]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  · have h2 := congrArg (MvPowerSeries.subst (R := ℂ)
      (fun _ : Fin 2 => (PowerSeries.X : PowerSeries ℂ))) h.2
    rw [MvPowerSeries.subst_add sX] at h2
    simp only [PowerSeries.subst] at h2 ⊢
    rw [MvPowerSeries.subst_comp_subst_apply sF sX, MvPowerSeries.subst_comp_subst_apply (sx 0) sX,
      MvPowerSeries.subst_comp_subst_apply (sx 1) sX] at h2
    simp only [MvPowerSeries.subst_X sX] at h2
    have h3 : MvPowerSeries.subst (fun _ : Unit => (PowerSeries.X : PowerSeries ℂ)) (logSeries χ)
        = logSeries χ := PowerSeries.X_subst _
    rw [h3] at h2
    exact h2

lemma coeff_comp (f h : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (PowerSeries.X * h) f) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff (n - d) (h ^ d) := by
  have hs : PowerSeries.HasSubst (PowerSeries.X * h) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have e : ∀ d, PowerSeries.coeff n ((PowerSeries.X * h) ^ d) =
      if d ≤ n then PowerSeries.coeff (n - d) (h ^ d) else 0 := fun d => by
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
  rw [PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [e, if_pos (by simpa [Nat.lt_succ_iff] using hd), smul_eq_mul]
  · intro d hd
    by_contra hn
    refine hd ?_
    simp only
    rw [e, if_neg (by simpa [Nat.lt_succ_iff] using hn), smul_zero]

lemma deg4 (f h : PowerSeries ℂ) (a b c : ℂ) (f0 : PowerSeries.coeff 0 f = 0)
    (f1 : PowerSeries.coeff 1 f = 1) (f2 : PowerSeries.coeff 2 f = a)
    (f3 : PowerSeries.coeff 3 f = b) (f4 : PowerSeries.coeff 4 f = c)
    (H : PowerSeries.subst (PowerSeries.X * h) f = f + f) :
    PowerSeries.coeff 3 h = -14 * c - 36 * a ^ 3 + 48 * a * b := by
  have k : ∀ n, _ := fun n => (coeff_comp f h n).symm.trans (congrArg (PowerSeries.coeff n) H)
  have k1 := k 1
  have k2 := k 2
  have k3 := k 3
  have k4 := k 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, f0, f1, f2, f3, f4, pow_succ,
    pow_zero, one_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, zero_mul, zero_add, Nat.reduceSub, Finset.sum_cons,
    Finset.sum_map, Finset.map_singleton, Finset.sum_singleton, Finset.map_cons,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Function.Embedding.refl_apply, Nat.succ_eq_add_one, Nat.reduceAdd] at k1 k2 k3 k4
  generalize PowerSeries.coeff 0 h = x0 at *
  generalize PowerSeries.coeff 1 h = x1 at *
  generalize PowerSeries.coeff 2 h = x2 at *
  generalize PowerSeries.coeff 3 h = x3 at *
  have e0 : x0 = 2 := by linear_combination k1
  subst e0
  have e1 : x1 = -2 * a := by linear_combination k2
  subst e1
  have e2 : x2 = 8 * a ^ 2 - 6 * b := by linear_combination k3
  subst e2
  linear_combination k4

lemma half (ζ : ℂ) (n : ℕ) (hn : 0 < n) (h1 : ζ ^ n = 1) (h : IsIntegral ℤ ((ζ - 1) / 2)) :
    ζ = 1 ∨ ζ = -1 := by
  by_cases hz : ζ = 1
  · exact Or.inl hz
  right
  have hζi : IsIntegral ℚ ζ := by
    refine IsIntegral.of_pow hn ?_
    rw [h1]; exact isIntegral_one
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hζi
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  let z : IntermediateField.adjoin ℚ {ζ} := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hz1 : z ^ n = 1 := Subtype.ext (by simpa [z] using h1)
  have hx : IsIntegral ℤ ((z - 1) / 2) := by
    have inj : Function.Injective ((IntermediateField.adjoin ℚ {ζ}).val.toRingHom.toIntAlgHom) :=
      Subtype.val_injective
    rw [← isIntegral_algHom_iff _ inj]
    exact h
  have hne : (z - 1) / 2 ≠ 0 := by
    intro h0
    have : z = 1 := by
      have := div_eq_zero_iff.1 h0
      rcases this with h | h
      · exact sub_eq_zero.1 h
      · norm_num at h
    exact hz (by simpa [z] using congrArg Subtype.val this)
  obtain ⟨m, hm, hm1⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one _ ℂ hne hx (by
    intro φ
    have h2 : (φ z) ^ n = 1 := by rw [← map_pow, hz1, map_one]
    have h3 : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h2 hn.ne'
    have e : φ ((z - 1) / 2) = (φ z - 1) / 2 := by
      rw [map_div₀, map_sub, map_one, map_ofNat]
    rw [e, norm_div]
    have := norm_sub_le (φ z) 1
    rw [h3, norm_one] at this
    norm_num
    linarith)
  have h4 : ((ζ - 1) / 2) ^ m = 1 := congrArg Subtype.val hm1
  have h5 := Complex.norm_eq_one_of_pow_eq_one h4 hm.ne'
  have h6 := Complex.norm_eq_one_of_pow_eq_one h1 hn.ne'
  rw [norm_div] at h5
  norm_num at h5
  have h7 : ‖ζ - 1‖ ^ 2 = 4 := by
    have : ‖ζ - 1‖ = 2 := by linarith
    rw [this]; norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h7
  have h8 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h6]; norm_num
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h7
  have h9 : ζ.re = -1 := by nlinarith
  have h10 : ζ.im = 0 := by rw [h9] at h8; nlinarith
  apply Complex.ext <;> simp [h9, h10]

lemma val_root (χ : DirichletCharacter ℂ N) (a : ZMod N) (ha : IsUnit a) :
    ∃ n, 0 < n ∧ χ a ^ n = 1 := by
  haveI : Finite (ZMod N)ˣ := by
    rcases N with _ | N
    · exact inferInstanceAs (Finite ℤˣ)
    · infer_instance
  refine ⟨orderOf χ, χ.orderOf_pos, ?_⟩
  rw [← MulChar.pow_apply' χ χ.orderOf_pos.ne', pow_orderOf_eq_one, MulChar.one_apply ha]

lemma val_integral (χ : DirichletCharacter ℂ N) (a : ZMod N) : IsIntegral ℤ (χ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨n, hn, h⟩ := val_root χ a ha
    refine IsIntegral.of_pow hn ?_
    rw [h]; exact isIntegral_one
  · rw [χ.map_nonunit ha]; exact isIntegral_zero

lemma at_two (χ : DirichletCharacter ℂ N) (F : MvPowerSeries (Fin 2) ℂ) (h : IsFormalGroupOf χ F)
    (hi : HasIntegralCoeffs F) : χ 2 = 0 ∨ χ 2 = 1 ∨ χ 2 = -1 := by
  by_cases h2 : IsUnit (2 : ZMod N)
  swap
  · exact Or.inl (χ.map_nonunit h2)
  right
  obtain ⟨n, hn, hr⟩ := val_root χ 2 h2
  obtain ⟨g, g0, gi, hg⟩ := diag χ F h hi
  obtain ⟨q, rfl⟩ := PowerSeries.X_dvd_iff.2 g0
  have h3 := deg4 (logSeries χ) q (χ 2 / 2) (χ 3 / 3) (χ 2 ^ 2 / 4) (by simp [logSeries])
    (log_c1 χ) (by simp [logSeries]) (by simp [logSeries])
    (by
      have : (4 : ZMod N) = 2 * 2 := by norm_num
      simp only [logSeries, PowerSeries.coeff_mk, Nat.cast_ofNat]
      rw [this, map_mul, pow_two]) hg
  have h4 := gi 4
  rw [show (4 : ℕ) = 3 + 1 from rfl, PowerSeries.coeff_succ_X_mul, h3] at h4
  have ht := val_integral χ 2
  have hb := val_integral χ 3
  refine half (χ 2) n hn hr ?_
  have hz : ∀ k : ℤ, IsIntegral ℤ (k : ℂ) := fun k => isIntegral_algebraMap
  have hinv : χ 2 ^ (n - 1) * χ 2 = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, hr]
  have h5 := ((ht.pow (n - 1)).pow 2).mul
    ((((hz 8).mul (ht.mul hb)).sub h4).sub (((hz 4).mul (ht.pow 2)).add ((hz 4).mul (ht.pow 3))))
  refine (congrArg (IsIntegral ℤ) ?_).mpr h5
  generalize χ 2 ^ (n - 1) = s at *
  push_cast
  linear_combination (-(χ 2 - 1) / 2 * (s * χ 2 + 1)) * hinv

lemma z7a : (2 : ZMod 7) ≠ 0 := by decide
lemma z7b : (4 : ZMod 7) = 2 * 2 := by decide
lemma z7c : ∀ a : ZMod 7, a ≠ 0 →
    a = 1 ∨ a = 2 ∨ a = 4 ∨ a = -1 * 1 ∨ a = -1 * 2 ∨ a = -1 * 4 := by decide

end P455306

open P455306 OMA.S_mo_455306_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_455306_c2.main := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨fun N χ => existsUnique χ, fun N χ F => at_two χ F, ?_, ?_⟩
  · exact MulChar.exists_mulChar_orderOf (ZMod 7) (n := 3) (by rw [ZMod.card]; norm_num)
      (Complex.isPrimitiveRoot_exp 3 (by norm_num))
  · intro χ F ho hF hi
    have h3 : χ ^ 3 = 1 := by rw [← ho]; exact pow_orderOf_eq_one χ
    have hp : ∀ a : ZMod 7, a ≠ 0 → χ a ^ 3 = 1 := fun a ha => by
      rw [← MulChar.pow_apply' χ (by norm_num), h3, MulChar.one_apply (isUnit_iff_ne_zero.2 ha)]
    have hm : χ (-1) = 1 := MulChar.val_neg_one_eq_one_of_odd_order (by decide : Odd 3) h3
    have h2 := hp 2 z7a
    have h1 : χ 2 = 1 := by
      rcases at_two χ F hF hi with h | h | h
      · rw [h] at h2; norm_num at h2
      · exact h
      · rw [h] at h2; norm_num at h2
    have h4 : χ 4 = 1 := by rw [z7b, map_mul, h1, one_mul]
    have hχ : χ = 1 := by
      refine MulChar.ext fun u => ?_
      rw [MulChar.one_apply_coe]
      have hu : (u : ZMod 7) ≠ 0 := u.ne_zero
      generalize (u : ZMod 7) = a at hu
      have := z7c a hu
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [map_mul, hm, h1, h4, map_one, one_mul]
    rw [hχ, orderOf_one] at ho
    norm_num at ho
