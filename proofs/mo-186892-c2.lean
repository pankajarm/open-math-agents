import OMAStatements.S_mo_186892_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_186892_c2
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_186892_c2.main := by
  intro d k hk t w ht hw z hz
  have hd : d ≠ 0 := by omega
  have hc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hn (x : ℂ) (hx : x^d = t) : x ≠ 0 := by
    intro h
    rw [h, zero_pow hd] at hx
    exact ht hx.symm
  have repr (m : ℕ) (x : ℂ) (hx : x^d = t) :
      sectionValue d m x = x^(m+1) / (d * t) := by
    have nx := hn x hx
    rw [sectionValue, div_eq_div_iff (mul_ne_zero hc (pow_ne_zero _ nx)) (mul_ne_zero hc ht)]
    rw [← hx]
    calc
      _ = x^m * (d * (x^(d-1) * x)) := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [pow_succ]; ring
  constructor
  · have nn : ‖w‖ = ‖z‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd).mp
      rw [← norm_pow, ← norm_pow, hw, hz]
    have same : Complex.normSq w = Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, nn]
    rw [repr _ z hz, repr _ z hz, same, Complex.normSq_eq_conj_mul_self,
      map_div₀, map_pow, map_mul, map_natCast, mul_pow]
    have ht' : conj t ≠ 0 := by simpa using ht
    have prod : z^(k+1) * z^(d-2-k+1) = t := by
      rw [← pow_add, show k+1+(d-2-k+1) = d by omega, hz]
    field_simp
    rw [← prod]
    ring
  intro ζ hζ
  have hz' : (ζ*z)^d = t := by rw [mul_pow,hζ.pow_eq_one,one_mul,hz]
  have eig : sectionValue d k (ζ*z) = ζ^(k+1) * sectionValue d k z := by
    rw [repr _ _ hz', repr _ z hz, mul_pow,mul_div_assoc]
  refine ⟨hz',eig,?_⟩
  have ne : sectionValue d k z ≠ 0 := by
    rw [repr _ z hz]
    exact div_ne_zero (pow_ne_zero _ (hn z hz)) (mul_ne_zero hc ht)
  intro e
  apply hζ.pow_ne_one_of_pos_of_lt (l := k+1) (by omega) (by omega)
  exact mul_right_cancel₀ ne (eig.symm.trans (e.trans (one_mul _).symm))
