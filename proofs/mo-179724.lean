import OMAStatements.S_mo_179724
import Mathlib

namespace OMA_H_S
open OMA.S_mo_179724 PowerSeries Finset

lemma key (k : Type) [Field k] [CharZero k] (m : ℕ) :
    Polynomial.C (((2*m+2).factorial : k)⁻¹ * (1/2)) * ((Polynomial.X+1)^(2*m+2) - (Polynomial.X-1)^(2*m+2)) =
    ∑ i ∈ range (m+1), Polynomial.C (((2*i+1).factorial : k)⁻¹ * ((2*(m-i)+1).factorial : k)⁻¹) * Polynomial.X^(2*i+1) := by
  ext d
  have h1 : (Polynomial.X - 1 : Polynomial k) = Polynomial.X + Polynomial.C (-1) := by
    rw [map_neg, map_one, sub_eq_add_neg]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, h1, Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_add_C_pow, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rcases Nat.even_or_odd' d with ⟨t, rfl | rfl⟩
  · rw [sum_eq_zero (fun i _ => if_neg (by omega))]
    by_cases ht : 2*t ≤ 2*m+2
    · have : Even (2*m+2 - 2*t) := ⟨m+1-t, by omega⟩
      rw [this.neg_one_pow]; ring
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · by_cases ht : t ≤ m
    · rw [sum_eq_single t (fun i _ hi => if_neg (by omega)) (fun h => absurd (mem_range.2 (by omega)) h), if_pos rfl]
      have : Odd (2*m+2 - (2*t+1)) := ⟨m-t, by omega⟩
      rw [this.neg_one_pow, Nat.cast_choose k (by omega : 2*t+1 ≤ 2*m+2)]
      have e : 2*m+2 - (2*t+1) = 2*(m-t)+1 := by omega
      rw [e]
      have f : ∀ n : ℕ, (n.factorial : k) ≠ 0 := fun n => Nat.cast_ne_zero.2 n.factorial_ne_zero
      have := f (2*m+2)
      have := f (2*t+1)
      have := f (2*(m-t)+1)
      field_simp
      ring
    · rw [sum_eq_zero (fun i hi => if_neg (by have := mem_range.1 hi; omega)), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma evens {M : Type} [AddCommMonoid M] (f : ℕ → M) (hf : ∀ a, a % 2 = 1 → f a = 0) (m : ℕ) :
    ∑ a ∈ range (2*m+1), f a = ∑ i ∈ range (m+1), f (2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by ring, sum_range_succ, sum_range_succ, ih, hf (2*m+1) (by omega), add_zero,
      sum_range_succ _ (m+1)]
    rfl

noncomputable def cm (k : Type) {R : Type} [Field k] [Ring R] [Algebra k R] (x : R) := coshMinusOneOverH2 (k := k) x

lemma diff (k : Type) [Field k] [CharZero k] {R : Type} [Ring R] [Algebra k R] (x : R) :
    (1/2 : k) • (cm k (x+1) - cm k (x-1)) = sinhArgOverH (k := k) x * PowerSeries.map (algebraMap k R) (sinhOverH k) := by
  ext n
  rw [coeff_smul, map_sub, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cm, coshMinusOneOverH2, sinhArgOverH, sinhOverH, coeff_mk, coeff_map]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [evens _ (fun a ha => by rw [if_neg (by omega), zero_mul]) m]
    have h0 : (2*m) % 2 = 0 := by omega
    rw [if_pos h0, if_pos h0]
    have := congrArg (Polynomial.aeval (R := k) x) (key k m)
    simp only [map_mul, map_sub, map_pow, map_add, map_one, map_sum, Polynomial.aeval_C, Polynomial.aeval_X] at this
    rw [← smul_sub, smul_smul, mul_comm (1/2 : k), Algebra.smul_def, map_mul, this]
    refine sum_congr rfl (fun i hi => ?_)
    have := mem_range.1 hi
    rw [if_pos (by omega), if_pos (by omega), show 2*m - 2*i = 2*(m-i) by omega, Algebra.smul_def,
      ← Algebra.commutes, mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul]
  · have h0 : ¬ (2*m+1) % 2 = 0 := by omega
    rw [if_neg h0, if_neg h0, sub_self, smul_zero, sum_eq_zero]
    intro a ha
    have := mem_range.1 ha
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · rw [if_neg (show ¬ (2*m+1 - 2*b) % 2 = 0 by omega), map_zero, mul_zero]
    · rw [if_neg (show ¬ (2*b+1) % 2 = 0 by omega), zero_mul]

lemma sqS (k : Type) [Field k] [CharZero k] : sinhSqOverH2 k = sinhOverH k * sinhOverH k := by
  have h := diff k (1 : k)
  have e : sinhArgOverH (k := k) (1:k) = sinhOverH k := by
    ext n; simp [sinhArgOverH, sinhOverH]
  rw [e, Algebra.algebraMap_self, PowerSeries.map_id] at h
  rw [id_eq] at h
  rw [← h]
  ext n
  simp only [cm, coshMinusOneOverH2, sinhSqOverH2, coeff_smul, map_sub, coeff_mk]
  split_ifs
  · rw [sub_self, zero_pow (by omega), smul_zero, sub_zero, one_add_one_eq_two]
    simp only [smul_eq_mul]
    rw [pow_succ (2:k) (n+1)]; ring
  · simp

lemma central (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (p : PowerSeries k) (f : PowerSeries R) :
    PowerSeries.map (algebraMap k R) p * f = f * PowerSeries.map (algebraMap k R) p := by
  ext n
  rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl (fun a _ => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_map]
  exact Algebra.commutes _ _

lemma semi (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] {z x y c : R} (h : SemiconjBy z x y) (hc : Commute z c) :
    C z * numSeries (k := k) x c = numSeries (k := k) y c * C z := by
  ext n
  rw [coeff_C_mul, coeff_mul_C]
  simp only [numSeries, coeff_mk]
  split_ifs
  · rw [mul_smul_comm, smul_mul_assoc, mul_sum, sum_mul]
    congr 1
    refine sum_congr rfl (fun j _ => ?_)
    exact (SemiconjBy.mul_right ((h.pow_right 2).pow_right j) ((hc.smul_right (4:k)).pow_right _))
  · simp

noncomputable def D (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (c : R) : PowerSeries R :=
  PowerSeries.mk fun n => if n % 2 = 0 then (((n + 2).factorial : k)⁻¹) • ((4 : k) • c) ^ (n / 2 + 1) else 0

lemma num (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (x c : R) (h : Commute x c) :
    C (x ^ 2 - (4 : k) • c) * numSeries (k := k) x c = (2 : k) • (cm k x - D k c) := by
  ext n
  rw [coeff_C_mul, coeff_smul, map_sub]
  simp only [numSeries, cm, coshMinusOneOverH2, D, coeff_mk]
  split_ifs with hn
  · have hc : Commute (x^2) ((4:k) • c) := (h.pow_left 2).smul_right _
    have := hc.mul_geom_sum₂ (n/2+1)
    simp only [Nat.add_sub_cancel] at this
    rw [mul_smul_comm, this, ← pow_mul, show 2*(n/2+1) = n+2 by omega, div_eq_mul_inv, mul_smul, smul_sub ((( n+2).factorial : k)⁻¹)]
  · simp

end OMA_H_S

open OMA.S_mo_179724 PowerSeries OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_179724.main := by
  intro k _ _
  have r1 : H' k * E' k = E' k * H' k + (2:k) • E' k := by
    have := RingQuot.mkAlgHom_rel k (Sl2Rel.he (k := k))
    simp only [map_sub, map_mul, map_smul] at this
    rw [← sub_eq_iff_eq_add']; exact this
  have r2 : H' k * F' k = F' k * H' k + (-2:k) • F' k := by
    have := RingQuot.mkAlgHom_rel k (Sl2Rel.hf (k := k))
    simp only [map_sub, map_mul, map_smul] at this
    rw [← sub_eq_iff_eq_add']; exact this
  have r3 : E' k * F' k = F' k * E' k + H' k := by
    have := RingQuot.mkAlgHom_rel k (Sl2Rel.ef (k := k))
    simp only [map_sub, map_mul] at this
    rw [← sub_eq_iff_eq_add']; exact this
  have alt : casimir k = (1 / 4 : k) • (H' k + 1) ^ 2 + F' k * E' k := by
    unfold casimir
    rw [r3]
    simp only [pow_two, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]
    module
  have sE : SemiconjBy (E' k) (H' k + 1) (H' k - 1) := by
    unfold SemiconjBy
    rw [sub_mul, mul_add, r1, mul_one, one_mul]; module
  have sF : SemiconjBy (F' k) (H' k - 1) (H' k + 1) := by
    unfold SemiconjBy
    rw [add_mul, mul_sub, r2, mul_one, one_mul]; module
  have cE : Commute (casimir k) (E' k) := by
    have h2 := (sE.pow_right 2).eq
    show _ * _ = _ * _
    conv_rhs => rw [alt]
    unfold casimir
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h2, mul_assoc]
  have cF : Commute (casimir k) (F' k) := by
    have h2 := (sF.pow_right 2).eq
    show _ * _ = _ * _
    conv_lhs => rw [alt]
    unfold casimir
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h2, mul_assoc]
  have cHEF : Commute (H' k) (E' k * F' k) := by
    show _ * _ = _ * _
    rw [← mul_assoc, r1, add_mul, mul_assoc, r2, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
    module
  have cHm : Commute (H' k) (H' k - 1) := (Commute.refl _).sub_right (Commute.one_right _)
  have cH : Commute (H' k) (casimir k) := by
    unfold casimir
    exact ((cHm.pow_right 2).smul_right _).add_right cHEF
  have surj := RingQuot.mkAlgHom_surjective k (Sl2Rel k)
  have cen : ∀ u : Usl2 k, casimir k * u = u * casimir k := by
    intro u
    obtain ⟨a, rfl⟩ := surj u
    show Commute _ _
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
    | grade1 i =>
      fin_cases i
      · exact cE
      · exact cF
      · exact cH.symm
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
  have cx : Commute (H' k - 1) (casimir k) := cH.sub_left (Commute.one_left _)
  have cy : Commute (H' k + 1) (casimir k) := cH.add_left (Commute.one_left _)
  have s0 : constantCoeff (sinhOverH k) = 1 := by simp [sinhOverH, ← coeff_zero_eq_constantCoeff_apply]
  have q0 : constantCoeff (sinhSqOverH2 k) = 1 := by
    rw [sqS, map_mul, s0, mul_one]
  have g0 : constantCoeff (gSeries (k := k) (H' k - 1) (casimir k)) = 1 := by
    rw [gSeries, map_mul, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply (sinhSqOverH2 k)⁻¹, constantCoeff_inv, q0]
    simp [numSeries]
  have g1 : coeff 1 (gSeries (k := k) (H' k - 1) (casimir k)) = 0 := by
    rw [gSeries, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have a : coeff 1 (numSeries (k := k) (H' k - 1) (casimir k)) = 0 := by simp [numSeries]
    have b : coeff 1 (sinhSqOverH2 k)⁻¹ = 0 := by
      rw [coeff_inv]
      simp [Finset.Nat.sum_antidiagonal_succ, sinhSqOverH2]
    simp only [zero_add]
    rw [a, coeff_map, b, map_zero, mul_zero, zero_mul, add_zero]
  have cg : C (H' k) * gSeries (k := k) (H' k - 1) (casimir k) = gSeries (k := k) (H' k - 1) (casimir k) * C (H' k) := by
    unfold gSeries
    rw [← mul_assoc, semi k cHm cH, mul_assoc, ← central, ← mul_assoc]
  have hE : phiH k * phiE k - phiE k * phiH k = (2 : k) • phiE k := by
    unfold phiH phiE
    rw [← mul_assoc, cg, mul_assoc, mul_assoc, ← mul_sub, ← map_mul, ← map_mul, ← map_sub, r1, add_sub_cancel_left]
    ext n
    simp only [coeff_smul, coeff_mul_C, mul_smul_comm]
  have hF : phiH k * phiF k - phiF k * phiH k = (-2 : k) • phiF k := by
    unfold phiH phiF
    rw [← map_mul, ← map_mul, ← map_sub, r2, add_sub_cancel_left]
    ext n
    simp only [coeff_smul, coeff_C]
    split_ifs <;> simp [Algebra.smul_def, map_neg, neg_mul]
  have EF : E' k * F' k = -(1/4 : k) • ((H' k - 1)^2 - (4:k) • casimir k) := by
    unfold casimir; module
  have FE : F' k * E' k = -(1/4 : k) • ((H' k + 1)^2 - (4:k) • casimir k) := by
    rw [alt]; module
  have prod : ∀ x : Usl2 k, Commute x (casimir k) →
      numSeries (k := k) x (casimir k) * C (-(1/4 : k) • (x^2 - (4:k) • casimir k)) = -(1/2 : k) • (cm k x - D k (casimir k)) := by
    intro x hx
    have c1 : Commute (x^2 - (4:k) • casimir k) x :=
      ((Commute.refl x).pow_left 2).sub_left ((hx.symm).smul_left _)
    have c2 : Commute (x^2 - (4:k) • casimir k) (casimir k) :=
      (hx.pow_left 2).sub_left ((Commute.refl _).smul_left _)
    have e : C (-(1/4 : k) • (x^2 - (4:k) • casimir k)) = (-(1/4 : k)) • C (x^2 - (4:k) • casimir k) := by
      ext n
      simp only [coeff_smul, coeff_C]
      split_ifs <;> simp [Algebra.smul_def, map_neg, neg_mul]
    rw [e, mul_smul_comm, ← semi k c1 c2, num k x _ hx, smul_smul]
    congr 1
    ring
  have half : ∀ a b : PowerSeries (Usl2 k), (-(1/2 : k)) • a - (-(1/2:k)) • b = (1/2 : k) • (b - a) := by
    intro a b; rw [neg_smul, neg_smul, neg_sub_neg, smul_sub]
  have hEF : phiE k * phiF k = (-(1/2 : k) • (cm k (H' k - 1) - D k (casimir k))) * PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ := by
    unfold phiE phiF gSeries
    rw [mul_assoc, mul_assoc, ← map_mul, central, ← mul_assoc, EF, prod _ cx]
  have hFE : phiF k * phiE k = (-(1/2 : k) • (cm k (H' k + 1) - D k (casimir k))) * PowerSeries.map (algebraMap k (Usl2 k)) (sinhSqOverH2 k)⁻¹ := by
    unfold phiF phiE gSeries
    rw [← mul_assoc, ← mul_assoc, semi k sF cF.symm, mul_assoc (numSeries _ _), ← central, mul_assoc, mul_assoc,
      central, ← map_mul, ← mul_assoc, FE, prod _ cy]
  have br : phiE k * phiF k - phiF k * phiE k = quantumBracket (k := k) (H' k) := by
    rw [hEF, hFE, ← sub_mul, smul_sub, smul_sub (-(1/2:k)) (cm k (H' k + 1))]
    rw [sub_sub_sub_cancel_right, half, diff, mul_assoc, ← map_mul, quantumBracket]
    congr 2
    rw [sqS, PowerSeries.mul_inv_rev, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by rw [s0]; exact one_ne_zero), one_mul]
  have cq : phiCq k = casimirMap (k := k) (casimir k) := by
    unfold phiCq
    rw [hEF, ← add_mul]
    unfold casimirMap
    congr 1
    have : (1/2 : k) • coshMinusOneOverH2 (k := k) (H' k - 1) + -(1/2 : k) • (cm k (H' k - 1) - D k (casimir k))
        = (1/2 : k) • D k (casimir k) := by unfold cm; rw [neg_smul, smul_sub, neg_sub, add_sub_cancel]
    rw [this]
    ext n
    simp only [D, coeff_smul, coeff_mk]
    split_ifs with h
    · rw [smul_pow, smul_smul, smul_smul]
      congr 1
      have e : (2:k)^(n+1) * 2 = 4^(n/2+1) := by
        rw [← pow_succ, show (4:k) = 2^2 by norm_num, ← pow_mul]
        congr 1; omega
      rw [← e]; ring
    · simp
  refine ⟨cen, alt, sqS k, ⟨by rw [coeff_zero_eq_constantCoeff_apply, s0], by rw [coeff_zero_eq_constantCoeff_apply, q0]⟩,
    fun R _ _ x c h => num k x c h, hE, hF, br, ?_, cq, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [phiE, coeff_mul_C, coeff_zero_eq_constantCoeff_apply, g0, one_mul]
    · rw [phiE, coeff_mul_C, g1, zero_mul]
    · simp [phiF]
    · simp [phiF, coeff_C]
    · simp [phiH]
    · simp [phiH, coeff_C]
  · constructor
    · simp [casimirMap, coeff_mul, sinhSqOverH2]
    · rw [← cq, phiCq, map_add]
      have a : coeff 1 (phiE k * phiF k) = 0 := by
        unfold phiF phiE
        rw [coeff_mul_C, coeff_mul_C, g1, zero_mul, zero_mul]
      have b : coeff 1 (sinhSqOverH2 k)⁻¹ = 0 := by
        rw [coeff_inv]
        simp [Finset.Nat.sum_antidiagonal_succ, sinhSqOverH2]
      rw [a, add_zero, coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp only [zero_add]
      rw [coeff_map, b, map_zero, mul_zero, zero_add, coeff_smul]
      simp [coshMinusOneOverH2]
  · rw [isUnit_iff_constantCoeff, g0]; exact isUnit_one
  · intro f
    obtain ⟨g, hg⟩ := surj (coeff 0 f)
    refine ⟨g, ?_⟩
    rw [← hg, coeff_zero_eq_constantCoeff_apply]
    clear hg
    induction g using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
    | grade1 i =>
      unfold phiLift
      rw [FreeAlgebra.lift_ι_apply]
      fin_cases i
      · show constantCoeff (phiE k) = E' k
        rw [phiE, map_mul, g0, one_mul, constantCoeff_C]
      · show constantCoeff (phiF k) = F' k
        rw [phiF, constantCoeff_C]
      · show constantCoeff (phiH k) = H' k
        rw [phiH, constantCoeff_C]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
