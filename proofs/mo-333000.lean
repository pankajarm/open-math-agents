import OMAStatements.S_mo_333000
import Mathlib

namespace OMA_H_O
open OMA.S_mo_333000

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma det' (γ : SL) : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
  have h := γ.2
  rwa [Matrix.det_fin_two] at h

lemma coe_act (γ : SL) (τ : UpperHalfPlane) :
    ((γ • τ : UpperHalfPlane) : ℂ) =
      ((γ.1 0 0 : ℂ) * (τ : ℂ) + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp

lemma im_den (γ : SL) (τ : UpperHalfPlane) :
    ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)).im = (γ.1 1 0 : ℝ) * τ.im := by
  simp [Complex.add_im, Complex.mul_im]

lemma den_ne (γ : SL) (τ : UpperHalfPlane) :
    ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ≠ 0 := by
  intro h
  have h1 := im_den γ τ
  rw [h, Complex.zero_im] at h1
  have h2 : (γ.1 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  have h3 : γ.1 1 0 = 0 := by exact_mod_cast h2
  rw [h3] at h
  have h4 : γ.1 1 1 = 0 := by
    have : (γ.1 1 1 : ℂ) = 0 := by simpa using h
    exact_mod_cast this
  have := det' γ
  rw [h3, h4] at this
  simp at this

lemma p1 (γ : SL) (τ : UpperHalfPlane) :
      HasDerivAt
        (fun z : ℂ => ((γ.1 0 0 : ℂ) * z + (γ.1 0 1 : ℂ)) / ((γ.1 1 0 : ℂ) * z + (γ.1 1 1 : ℂ)))
        (((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ 2)⁻¹ (τ : ℂ) := by
  have hn := den_ne γ τ
  have hd : (γ.1 0 0 : ℂ) * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by exact_mod_cast det' γ
  have h1 := (((hasDerivAt_id (τ : ℂ)).const_mul (γ.1 0 0 : ℂ)).add_const (γ.1 0 1 : ℂ))
  have h2 := (((hasDerivAt_id (τ : ℂ)).const_mul (γ.1 1 0 : ℂ)).add_const (γ.1 1 1 : ℂ))
  have h3 := h1.div h2 hn
  refine h3.congr_deriv ?_
  simp only [id]
  rw [inv_eq_one_div]
  congr 1
  linear_combination hd

lemma p2 (k : ℤ) (f : UpperHalfPlane → ℂ) (γ : SL) (τ : UpperHalfPlane)
      (hc : γ.1 1 0 ≠ 0) (ht : 1 < τ.im) (hf : f τ ≠ 0)
      (h1 : f (γ • τ) = ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k * f τ)
      (h2 : f (γ • τ) * (((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ 2)⁻¹ = f τ) :
      k = 2 := by
  have hn := den_ne γ τ
  have hi := im_den γ τ
  have hj : 1 < ‖(γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)‖ := by
    refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
    rw [hi, abs_mul, abs_of_pos τ.im_pos]
    have : (1 : ℝ) ≤ |(γ.1 1 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc
    nlinarith
  generalize (γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ) = j at *
  rw [h1] at h2
  have h3 : j ^ k = j ^ (2 : ℤ) := by
    have h5 : j ^ k * f τ = j ^ 2 * f τ := by
      have hj2 : j ^ 2 ≠ 0 := pow_ne_zero _ hn
      calc j ^ k * f τ = j ^ 2 * (j ^ k * f τ * (j ^ 2)⁻¹) := by field_simp
        _ = _ := by rw [h2]
    have := mul_right_cancel₀ hf h5
    exact_mod_cast this
  have h4 := congrArg norm h3
  rw [norm_zpow, norm_zpow] at h4
  exact zpow_right_injective₀ (by linarith) hj.ne' h4

lemma p3 (p : ℕ) (hp : Nat.Prime p) (a b : ℤ) (k : ℕ) (hk : 1 ≤ k) :
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C ((p : ℤ) ^ (k - 1)) =
        Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X + Polynomial.C (p : ℤ) ↔
        a = b ∧ k = 2) := by
  constructor
  · intro h
    have h0 := congrArg (Polynomial.eval 0) h
    have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at h0 h1
    have h2 : (p : ℤ) ^ (k - 1) = p := by linarith
    refine ⟨by linarith, ?_⟩
    have h3 : p ^ (k - 1) = p ^ 1 := by rw [pow_one]; exact_mod_cast h2
    have := Nat.pow_right_injective hp.two_le h3
    omega
  · rintro ⟨rfl, rfl⟩
    simp

lemma key (d : ℕ) (hd : 0 < d) (γ : SL) (c : ℤ) (hc : γ.1 1 0 = d * c) :
    ∃ γ' : SL, γ'.1 0 0 = γ.1 0 0 ∧ γ'.1 1 1 = γ.1 1 1 ∧ γ'.1 1 0 = c ∧
      ∀ τ : UpperHalfPlane, scaleUpper d hd (γ • τ) = γ' • scaleUpper d hd τ := by
  have hdet := det' γ
  refine ⟨⟨!![γ.1 0 0, γ.1 0 1 * d; c, γ.1 1 1], ?_⟩, by simp, by simp, by simp, ?_⟩
  · rw [Matrix.det_fin_two_of]
    rw [hc] at hdet
    linear_combination hdet
  · intro τ
    apply UpperHalfPlane.ext
    refine Eq.trans ?_ (coe_act _ _).symm
    have e : ((scaleUpper d hd (γ • τ) : UpperHalfPlane) : ℂ) =
      (d : ℂ) * ((γ • τ : UpperHalfPlane) : ℂ) := rfl
    rw [coe_act, hc] at e
    refine e.trans ?_
    change _ = (((γ.1 0 0 : ℤ) : ℂ) * ((d : ℂ) * (τ : ℂ)) + ((γ.1 0 1 * d : ℤ) : ℂ)) /
      ((c : ℂ) * ((d : ℂ) * (τ : ℂ)) + ((γ.1 1 1 : ℤ) : ℂ))
    push_cast
    rw [← mul_div_assoc]
    congr 1 <;> ring

lemma raise (d : ℕ) (hd : 0 < d) (k : ℤ) (f : UpperHalfPlane → ℂ) (γ γ' : SL) (c : ℤ)
    (hc : γ.1 1 0 = d * c) (h11 : γ'.1 1 1 = γ.1 1 1) (h10 : γ'.1 1 0 = c)
    (hs : ∀ τ : UpperHalfPlane, scaleUpper d hd (γ • τ) = γ' • scaleUpper d hd τ)
    (hf : ∀ τ : UpperHalfPlane,
      f (γ' • τ) = ((γ'.1 1 0 : ℂ) * (τ : ℂ) + (γ'.1 1 1 : ℂ)) ^ k * f τ) (τ : UpperHalfPlane) :
    levelRaise d hd f (γ • τ) =
      ((γ.1 1 0 : ℂ) * (τ : ℂ) + (γ.1 1 1 : ℂ)) ^ k * levelRaise d hd f τ := by
  unfold levelRaise
  rw [hs, hf, h11, h10, hc]
  change ((c : ℂ) * ((d : ℂ) * (τ : ℂ)) + _) ^ k * _ = _
  push_cast
  congr 2
  ring

lemma z0 (N : ℕ) (a : ℤ) : ((a : ℤ) : ZMod N) = 0 ↔ (N : ℤ) ∣ a := CharP.intCast_eq_zero_iff (ZMod N) N a
lemma z1 (N : ℕ) (a : ℤ) : ((a : ℤ) : ZMod N) = 1 ↔ (N : ℤ) ∣ a - 1 := by
  rw [← z0]; push_cast; exact sub_eq_zero.symm

lemma p4 (M d N : ℕ) (hd : 0 < d) (hN : M * d ∣ N) (k : ℤ) (f : UpperHalfPlane → ℂ) :
      (IsWeightKMod (CongruenceSubgroup.Gamma0 M) k f →
        IsWeightKMod (CongruenceSubgroup.Gamma0 N) k (levelRaise d hd f)) ∧
      (IsWeightKMod (CongruenceSubgroup.Gamma1 M) k f →
        IsWeightKMod (CongruenceSubgroup.Gamma1 N) k (levelRaise d hd f)) := by
  obtain ⟨t, rfl⟩ := hN
  have hM : (M : ℤ) ∣ ((M * d * t : ℕ) : ℤ) := ⟨d * t, by push_cast; ring⟩
  constructor
  · intro hf γ hγ τ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    obtain ⟨u, hu⟩ := (z0 _ _).1 hγ
    have hc : γ.1 1 0 = d * (M * (t * u)) := by
      refine hu.trans ?_
      push_cast; ring
    obtain ⟨γ', h00, h11, h10, hs⟩ := key d hd γ _ hc
    refine raise d hd k f γ γ' _ hc h11 h10 hs (hf γ' ?_) τ
    rw [CongruenceSubgroup.Gamma0_mem]
    exact (z0 _ _).2 ⟨_, h10⟩
  · intro hf γ hγ τ
    rw [CongruenceSubgroup.Gamma1_mem] at hγ
    obtain ⟨ha, he, hγ⟩ := hγ
    obtain ⟨u, hu⟩ := (z0 _ _).1 hγ
    have hc : γ.1 1 0 = d * (M * (t * u)) := by
      refine hu.trans ?_
      push_cast; ring
    obtain ⟨γ', h00, h11, h10, hs⟩ := key d hd γ _ hc
    refine raise d hd k f γ γ' _ hc h11 h10 hs (hf γ' ?_) τ
    rw [CongruenceSubgroup.Gamma1_mem]
    refine ⟨(z1 _ _).2 ?_, (z1 _ _).2 ?_, (z0 _ _).2 ⟨_, h10⟩⟩
    · have := hM.trans ((z1 _ _).1 ha)
      rw [← h00] at this
      exact this
    · have := hM.trans ((z1 _ _).1 he)
      rw [← h11] at this
      exact this

lemma p5 (d : ℕ) (hd : 0 < d) (a : ℕ → ℂ) (s : ℂ) (_ : a 0 = 0) :
      (∑' n : ℕ, oldformCoeff d a n / (n : ℂ) ^ s) =
        (d : ℂ) ^ (-s) * (∑' n : ℕ, a n / (n : ℂ) ^ s) := by
  have hinj : Function.Injective (fun n : ℕ => d * n) := fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun n => ?_
    simp only [oldformCoeff, dvd_mul_right, if_true, Nat.mul_div_cancel_left n hd]
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · intro n hn
    by_contra h
    apply hn
    have : ¬ d ∣ n := fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩
    simp [oldformCoeff, this]

lemma neg0 (N : ℕ) : (-1 : SL) ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp

lemma p6 (N : ℕ) (k : ℤ) (hk : Odd k) (f : UpperHalfPlane → ℂ)
      (hf : IsWeightKMod (CongruenceSubgroup.Gamma0 N) k f) (τ : UpperHalfPlane) : f τ = 0 := by
  have h := hf (-1) (neg0 N) τ
  have h1 : (-1 : SL) • τ = τ := by
    apply UpperHalfPlane.ext
    rw [coe_act]
    simp
  rw [h1] at h
  have h2 : (((-1 : SL).1 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((-1 : SL).1 1 1 : ℤ) : ℂ) = -1 := by simp
  rw [h2, hk.neg_one_zpow] at h
  linear_combination h / 2

lemma p7 (N : ℕ) : (-1 : SL) ∈ CongruenceSubgroup.Gamma1 N ↔ N = 1 ∨ N = 2 := by
  rw [CongruenceSubgroup.Gamma1_mem]
  have h : ((-1 : ℤ) : ZMod N) = 1 ↔ N = 1 ∨ N = 2 := by
    rw [z1, ← Nat.dvd_prime Nat.prime_two]
    rw [show (-1 - 1 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, dvd_neg, Int.natCast_dvd_natCast]
  rw [← h]
  simp

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_333000.main :=
  ⟨OMA_H_O.p1, OMA_H_O.p2, OMA_H_O.p3, OMA_H_O.p4, OMA_H_O.p5, OMA_H_O.p6,
    fun N => ⟨OMA_H_O.neg0 N, OMA_H_O.p7 N⟩⟩
