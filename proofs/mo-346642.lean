import OMAStatements.S_mo_346642
import Mathlib

namespace OMA_H_S
open OMA.S_mo_346642

lemma key (a x : ℝ) (ha : 0 < a) (hx : 0 < x) (h : x ≠ a) :
    x ^ a * Real.exp (-x) < a ^ a * Real.exp (-a) := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos ha, ← Real.exp_add, ← Real.exp_add,
    Real.exp_lt_exp]
  have h1 : x / a ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq ha.ne']; exact h
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hx ha) h1
  rw [Real.log_div hx.ne' ha.ne'] at h2
  have h3 := mul_lt_mul_of_pos_left h2 ha
  have h4 : a * (x / a - 1) = x - a := by field_simp
  rw [h4] at h3
  nlinarith

lemma ent (n : ℕ) : sphereEntropy n = (2 * Real.sqrt Real.pi / Real.Gamma (((n : ℝ) + 1) / 2)) *
    (((n:ℝ)/2) ^ ((n : ℝ) / 2) * Real.exp (-((n:ℝ)/2))) := by
  unfold sphereEntropy
  congr 1
  have : (n:ℝ) / (2 * Real.exp 1) = ((n:ℝ)/2) * Real.exp (-1) := by
    rw [Real.exp_neg]; field_simp
  rw [this, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

lemma sph (n : ℕ) (hn : 1 ≤ n) (R : ℝ) (hR : 0 < R) :
    sphereF n R (R ^ 2 / (2 * (n : ℝ))) = sphereEntropy n ∧
    (∀ t₀ : ℝ, 0 < t₀ → t₀ ≠ R ^ 2 / (2 * (n : ℝ)) → sphereF n R t₀ < sphereEntropy n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [ent]
    unfold sphereF
    have : R ^ 2 / (4 * (R ^ 2 / (2 * (n : ℝ)))) = (n:ℝ)/2 := by
      field_simp; ring
    rw [this, mul_assoc]
  · intro t ht hne
    rw [ent]
    unfold sphereF
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left
    · apply key _ _ (by positivity) (by positivity)
      intro h
      apply hne
      field_simp at h ⊢
      nlinarith
    · have := Real.Gamma_pos_of_pos (show (0:ℝ) < ((n:ℝ)+1)/2 by positivity)
      have := Real.sqrt_pos.2 Real.pi_pos
      positivity

lemma e1 : sphereEntropy 1 = Real.sqrt (2 * Real.pi / Real.exp 1) := by
  unfold sphereEntropy
  have : (((1:ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [this, Real.Gamma_one, div_one, Nat.cast_one, ← Real.sqrt_eq_rpow]
  rw [show 2 * Real.sqrt Real.pi = Real.sqrt (4 * Real.pi) by
    rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp
  ring

lemma e2 : sphereEntropy 2 = 4 / Real.exp 1 := by
  unfold sphereEntropy
  have : (((2:ℕ) : ℝ) + 1) / 2 = 1/2 + 1 := by norm_num
  rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have h2 : (((2:ℕ) : ℝ)) / 2 = 1 := by norm_num
  rw [h2, Real.rpow_one]
  have := (Real.sqrt_pos.2 Real.pi_pos).ne'
  push_cast
  field_simp
  ring

lemma e3 : sphereEntropy 3 = Real.sqrt (27 * Real.pi / (2 * Real.exp 1 ^ 3)) := by
  unfold sphereEntropy
  have : (((3:ℕ) : ℝ) + 1) / 2 = 1 + 1 := by norm_num
  rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one, mul_one, div_one]
  symm
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]
  rw [show ((3:ℕ):ℝ) / 2 * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by push_cast; ring, Real.rpow_natCast]
  push_cast
  field_simp
  ring

end OMA_H_S

open OMA.S_mo_346642 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_346642.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro X _ _
    have dense : ∀ S : Set X, IsGenericSet S → Dense S := by
      rintro S ⟨U, hU, hS⟩
      exact (dense_iInter_of_isOpen (fun n => (hU n).1) (fun n => (hU n).2)).mono hS
    have od : ∀ S : Set X, IsOpen S → Dense S → IsGenericSet S := fun S h1 h2 =>
      ⟨fun _ => S, fun _ => ⟨h1, h2⟩, Set.iInter_subset (fun _ : ℕ => S) 0⟩
    have inter : ∀ A : ℕ → Set X, (∀ n, IsGenericSet (A n)) → IsGenericSet (⋂ n, A n) := by
      intro A hA
      choose U hU hS using hA
      refine ⟨fun m => U m.unpair.1 m.unpair.2, fun m => hU _ _, ?_⟩
      refine Set.subset_iInter fun n => subset_trans ?_ (hS n)
      refine Set.subset_iInter fun k => ?_
      refine (Set.iInter_subset _ (Nat.pair n k)).trans ?_
      simp [Nat.unpair_pair]
    refine ⟨dense, ?_, inter, ?_, ?_⟩
    · rintro S T ⟨U, hU, hS⟩ h
      exact ⟨U, hU, hS.trans h⟩
    · intro f c hf h
      have h1 : IsOpen {x | f x < c} := isOpen_lt hf continuous_const
      have h2 : Dense {x | f x < c} := by
        rw [dense_iff_inter_open]
        rintro V hV ⟨x, hx⟩
        by_cases hc : f x < c
        · exact ⟨x, hx, hc⟩
        · obtain ⟨y, hy, hy'⟩ := h x (not_lt.1 hc) V (hV.mem_nhds hx)
          exact ⟨y, hy, hy'⟩
      exact ⟨h1, h2, od _ h1 h2⟩
    · intro f c hf h
      have hg : IsGenericSet {x | ∀ n, f x ≠ c n} := by
        have : {x | ∀ n, f x ≠ c n} = ⋂ n, {x | f x ≠ c n} := by
          ext x; simp
        rw [this]
        refine inter _ fun n => od _ (isOpen_ne_fun hf continuous_const) ?_
        rw [dense_iff_inter_open]
        rintro V hV ⟨x, hx⟩
        by_cases hc : f x = c n
        · obtain ⟨y, hy, hy'⟩ := h n x hc V (hV.mem_nhds hx)
          exact ⟨y, hy, hy'⟩
        · exact ⟨x, hx, hc⟩
      exact ⟨hg, dense _ hg⟩
  · intro n hn R hR
    obtain ⟨h1, h2⟩ := sph n hn R hR
    have hle : ∀ t₀ : ℝ, 0 < t₀ → sphereF n R t₀ ≤ sphereEntropy n := by
      intro t ht
      by_cases h : t = R ^ 2 / (2 * (n : ℝ))
      · rw [h, h1]
      · exact (h2 t ht h).le
    refine ⟨h1, hle, ?_, h2⟩
    intro t ht
    constructor
    · intro he
      by_contra h
      exact (h2 t ht h).ne he
    · intro h; rw [h, h1]
  · have he := Real.exp_one_gt_d9
    have he' := Real.exp_one_lt_d9
    have hp := Real.pi_gt_d2
    have hp' := Real.pi_lt_d2
    have h0 := Real.exp_pos 1
    have hlo : (2.7:ℝ) < Real.exp 1 := by linarith
    have hhi : Real.exp 1 < 2.72 := by linarith
    have c1 : Real.exp 1 ^ 3 < 2.72 ^ 3 := pow_lt_pow_left₀ hhi h0.le (by norm_num)
    refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
    · rw [e3, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ (by positivity)]
      nlinarith
    · rw [e3, e2, Real.sqrt_lt' (by positivity), div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have : 27 * Real.pi < 32 * Real.exp 1 := by linarith
      have := mul_lt_mul_of_pos_right this (pow_pos h0 2)
      nlinarith
    · rw [e2, e1, Real.lt_sqrt (by positivity), div_pow, div_lt_div_iff₀ (by positivity) h0]
      have : 16 < 2 * Real.pi * Real.exp 1 := by nlinarith
      have := mul_lt_mul_of_pos_right this h0
      nlinarith
  · intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have a0 : shrinkerEigenvalue n 0 = -1 := by simp [shrinkerEigenvalue]
    have a1 : shrinkerEigenvalue n 1 = -(1 / 2 : ℝ) := by
      unfold shrinkerEigenvalue; push_cast; field_simp; ring
    have a2 : shrinkerEigenvalue n 2 = 1 / (n : ℝ) := by
      unfold shrinkerEigenvalue; push_cast; field_simp; ring
    have big : ∀ k : ℕ, 2 ≤ k → 1 / (n : ℝ) ≤ shrinkerEigenvalue n k := by
      intro k hk
      have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
      unfold shrinkerEigenvalue
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have : (1 / (n:ℝ) + 1) * (2 * n) = 2 + 2 * n := by field_simp
      rw [this]
      nlinarith
    refine ⟨a0, a1, a2, big, fun k => ⟨fun h => ?_, ?_⟩⟩
    · by_contra hc
      have := big k (by omega)
      have : 0 < 1 / (n:ℝ) := by positivity
      linarith
    · rintro (rfl | rfl)
      · rw [a0]; norm_num
      · rw [a1]; norm_num
