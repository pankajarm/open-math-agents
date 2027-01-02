import OMAStatements.S_mo_272869_c2
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

open OMA.S_mo_272869_c2 PowerSeries

variable {p : ℕ} [Fact p.Prime]

private lemma separate : Function.Injective (@iwasawa p _) := by
  intro μ ν h
  have ht (n : ℕ) : μ (mahler n) = ν (mahler n) := by
    have e := congrArg (coeff n) h
    simpa only [iwasawa, coeff_mk] using e
  have term (n : ℕ) (a : ℤ_[p]) : PadicInt.mahlerTerm a n = a • mahler n := by
    ext x
    rw [PadicInt.mahlerTerm_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  apply ContinuousLinearMap.ext
  intro f
  have hs := PadicInt.hasSum_mahler f
  apply (hs.map μ μ.continuous).unique
  apply (hs.map ν ν.continuous).congr_fun
  intro n
  simp only [Function.comp_apply, term, map_smul, ht]

private lemma masses (q : ℤ_[p]) (hq : ‖q‖ < 1) :
    ∃ μ : ZpMeasure p, ∀ f : C(ℤ_[p], ℤ_[p]),
      HasSum (fun n : ℕ => q^n * f n) (μ f) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have bound (n : ℕ) (f : C(ℤ_[p], ℤ_[p])) : ‖q^n * f n‖ ≤ ‖q‖^n :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (PadicInt.norm_le_one _)).trans (norm_pow_le _ _))
  have hs (f : C(ℤ_[p], ℤ_[p])) : Summable (fun n : ℕ => q^n * f n) :=
    Summable.of_norm_bounded hg (fun n => bound n f)
  let μ : ZpMeasure p :=
    { toFun := fun f => ∑' n : ℕ, q^n * f n
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply,mul_add]
        exact (hs f).tsum_add (hs g)
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        rw [← (hs f).tsum_mul_left c]
        apply tsum_congr
        intro n
        exact mul_left_comm _ _ _
      cont := continuous_tsum (fun _ => continuous_const.mul (continuous_eval_const _)) hg bound }
  exact ⟨μ,fun f => (hs f).hasSum⟩

private lemma transformed (q : ℤ_[p]) (μ : ZpMeasure p)
    (h : ∀ f : C(ℤ_[p], ℤ_[p]), HasSum (fun n : ℕ => q^n * f n) (μ f)) :
    (1 - C q * (1 + X)) * iwasawa μ = 1 := by
  have hs (k : ℕ) : HasSum (fun n : ℕ => q^n * (n.choose k : ℤ_[p])) (μ (mahler k)) := by
    simpa only [mahler_natCast_eq] using h (mahler k)
  have first : μ (mahler 0) = 1 + q * μ (mahler 0) := by
    calc
      μ (mahler 0) = _ := (hs 0).tsum_eq.symm
      _ = _ := (hs 0).summable.tsum_eq_zero_add
      _ = 1 + q * μ (mahler 0) := by
        congr 1
        · simp
        · apply HasSum.tsum_eq
          apply ((hs 0).mul_left q).congr_fun
          intro n
          simp [pow_succ', Nat.choose_zero_right]
  have more (k : ℕ) : μ (mahler (k+1)) = q * (μ (mahler (k+1)) + μ (mahler k)) := by
    calc
      μ (mahler (k+1)) = _ := (hs (k+1)).tsum_eq.symm
      _ = _ := (hs (k+1)).summable.tsum_eq_zero_add
      _ = q * (μ (mahler (k+1)) + μ (mahler k)) := by
        simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_add]
        apply HasSum.tsum_eq
        apply (((hs (k+1)).add (hs k)).mul_left q).congr_fun
        intro n
        rw [Nat.choose_succ_succ', Nat.cast_add,pow_succ]
        ring
  rw [sub_mul, one_mul, mul_assoc, add_mul, one_mul]
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_C_mul, map_add, coeff_one]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, if_pos rfl]
    simp only [iwasawa,coeff_mk]
    exact sub_eq_iff_eq_add.mpr first
  | succ n =>
    rw [coeff_succ_X_mul, if_neg (Nat.succ_ne_zero _)]
    simp only [iwasawa,coeff_mk]
    exact sub_eq_zero.mpr (more n)

private lemma affine (r d : ℕ) (hr : 0 < r) :
    let q := (p : ℤ_[p]) ^ (r*d)
    let Z := PowerSeries.mk (fun n : ℕ => q ^ n)
    (1 - C q * X) * Z = 1 ∧ X * derivative ℤ_[p] Z = Z * pointSeries p r d := by
  intro q Z
  have cnt : pointSeries p r d = C q * (X * Z) := by
    apply PowerSeries.ext
    intro n
    rw [pointSeries, coeff_mk, coeff_C_mul]
    cases n with
    | zero => rw [if_pos rfl,coeff_zero_X_mul,mul_zero]
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero _),Nat.card_fun,Nat.card_fin,
        GaloisField.card _ _ (Nat.mul_pos hr (Nat.succ_pos n)).ne',
        coeff_succ_X_mul, coeff_mk, Nat.cast_pow,Nat.cast_pow]
      unfold q
      rw [← pow_succ', ← pow_mul, ← pow_mul, Nat.mul_right_comm]
  have hz : (1 - C q * X) * Z = 1 := by
    rw [sub_mul,one_mul,mul_assoc]
    apply PowerSeries.ext
    intro n
    rw [map_sub,coeff_C_mul,coeff_one]
    cases n with
    | zero => simp [Z,coeff_zero_X_mul]
    | succ n => simp [Z,coeff_succ_X_mul,pow_succ']
  have e := congrArg (derivative ℤ_[p]) hz
  rw [Derivation.leibniz, map_sub, derivative_one, Derivation.leibniz, derivative_X,
    derivative_C, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    mul_zero,add_zero,zero_sub,mul_neg,← sub_eq_add_neg,sub_eq_zero] at e
  refine ⟨hz,?_⟩
  calc
    X * derivative ℤ_[p] Z = X * (Z * ((1 - C q * X) * derivative ℤ_[p] Z)) := by
      rw [← mul_assoc Z, mul_comm Z (1 - C q * X), hz, one_mul]
    _ = Z * pointSeries p r d := by rw [e,cnt]; ring

theorem OMA.solution : type_of% @OMA.S_mo_272869_c2.main := by
  intro p _ r d hr hd q Z
  have hq : ‖q‖ < 1 :=
    (PadicInt.norm_lt_one_iff_dvd q).mpr (dvd_pow_self _ (Nat.mul_pos hr hd).ne')
  obtain ⟨μ,hμ⟩ := masses q hq
  obtain ⟨hz,hp⟩ := affine (p := p) r d hr
  have hm := transformed q μ hμ
  refine ⟨hz,hp,μ,hμ,fun ν => ⟨?_,fun e => e.symm ▸ hm⟩⟩
  intro he
  apply separate
  calc
    iwasawa ν = iwasawa ν * ((1 - C q * (1 + X)) * iwasawa μ) := by rw [hm, mul_one]
    _ = iwasawa μ := by rw [← mul_assoc,mul_comm (iwasawa ν),he,one_mul]
