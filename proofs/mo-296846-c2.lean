import OMAStatements.S_mo_296846_c2
import Mathlib

namespace K296846
open OMA.S_mo_296846_c2

lemma avg (m k : ℕ) (hm : 0 < m) (hk : ¬ m ∣ k) (x : ℝ) :
    ∑ j ∈ Finset.range m, Real.cos (k * (x + 2 * Real.pi * j / m)) = 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  set z := Complex.exp (2 * Real.pi * Complex.I / m) with hzd
  have h1 : z ^ k ≠ 1 := fun h => hk ((hz.pow_eq_one_iff_dvd k).1 h)
  have h2 : ∑ j ∈ Finset.range m, (z ^ k) ^ j = 0 := by
    rw [geom_sum_eq h1, ← pow_mul, mul_comm k m, pow_mul, hz.pow_eq_one, one_pow, sub_self, zero_div]
  have h3 : ∀ j : ℕ, Real.cos (k * (x + 2 * Real.pi * j / m))
      = (Complex.exp ((k * x : ℝ) * Complex.I) * (z ^ k) ^ j).re := by
    intro j
    rw [← Complex.exp_ofReal_mul_I_re, hzd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun j _ => h3 j, ← Complex.re_sum, ← Finset.mul_sum, h2, mul_zero, Complex.zero_re]

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

lemma core (N m : ℕ) (g : ℝ → F) (hN : N < 2 * m) (h : Band N g)
    (hper : ∀ (x : ℝ) (j : ℕ), g (x + 2 * Real.pi * j / m) = g x) (hev : ∀ x, g (-x) = g x) :
    ∃ U V : F, ∀ x, g x = U + Real.cos (m * x) • V := by
  obtain ⟨a, b, hab⟩ := h
  have hm : 0 < m := by omega
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e1 : ∀ x, g x = ∑ k ∈ Finset.range (N + 1), Real.cos (k * x) • a k := by
    intro x
    have h2 : (2 : ℝ) • g x = (2 : ℝ) • ∑ k ∈ Finset.range (N + 1), Real.cos (k * x) • a k := by
      calc (2 : ℝ) • g x = g x + g (-x) := by rw [hev, two_smul]
        _ = _ := by
          rw [hab x, hab (-x), ← Finset.sum_add_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_neg, Real.cos_neg, Real.sin_neg]
          module
    exact smul_right_injective F (two_ne_zero) h2
  refine ⟨a 0, if m ≤ N then a m else 0, fun x => ?_⟩
  have h3 : (m : ℝ) • g x = (m : ℝ) • (a 0 + Real.cos (m * x) • (if m ≤ N then a m else 0)) := by
    calc (m : ℝ) • g x = ∑ j ∈ Finset.range m, g (x + 2 * Real.pi * j / m) := by
          simp [hper, Nat.cast_smul_eq_nsmul]
      _ = ∑ k ∈ Finset.range (N + 1),
          (∑ j ∈ Finset.range m, Real.cos (k * (x + 2 * Real.pi * j / m))) • a k := by
          simp only [e1, Finset.sum_smul]
          exact Finset.sum_comm
      _ = ∑ k ∈ Finset.range (N + 1), ((if k = 0 then (m : ℝ) • a 0 else 0) +
          (if k = m then ((m : ℝ) * Real.cos (m * x)) • a m else 0)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkN := Finset.mem_range.1 hk
          by_cases h0 : k = 0
          · subst h0
            simp [hm.ne]
          by_cases h1 : k = m
          · subst h1
            have : ∀ j : ℕ, Real.cos (k * (x + 2 * Real.pi * j / k)) = Real.cos (k * x) := by
              intro j
              rw [← Real.cos_add_nat_mul_two_pi (k * x) j]
              congr 1; field_simp
            simp [this, h0]
          · rw [avg m k hm _ x]
            · simp [h0, h1]
            · rintro ⟨c, rfl⟩
              rcases c with _ | _ | c
              · simp at h0
              · simp at h1
              · nlinarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_range, Nat.lt_succ_iff, Nat.zero_le, if_true]
          split_ifs <;> module
  exact smul_right_injective F hmR h3

lemma seg (N m : ℕ) (φ : E → F) (p v : E) (hN : N < 2 * m)
    (h : Band N (fun x => φ (p + Real.cos (m * x) • v))) (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    φ (p + t • v) = φ p + t • (φ (p + v) - φ p) := by
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    exact_mod_cast this.ne'
  obtain ⟨U, V, hUV⟩ := core N m _ hN h
    (fun x j => by
      have : Real.cos (m * (x + 2 * Real.pi * j / m)) = Real.cos (m * x) := by
        rw [← Real.cos_add_nat_mul_two_pi (m * x) j]
        congr 1; field_simp
      simp only [this])
    (fun x => by simp only [mul_neg, Real.cos_neg])
  have key : ∀ t ∈ Set.Icc (-1 : ℝ) 1, φ (p + t • v) = U + t • V := by
    intro t ht
    have := hUV (Real.arccos t / m)
    simpa only [mul_div_cancel₀ _ hm, Real.cos_arccos ht.1 ht.2] using this
  have h0 := key 0 (by constructor <;> norm_num)
  have h1 := key 1 (by constructor <;> norm_num)
  simp only [zero_smul, add_zero, one_smul] at h0 h1
  rw [key t ht, h0, h1]; module

lemma wave (N : ℕ) (hN : 1 ≤ N) (p v : E) : Band N (fun x => p + Real.cos (N * x) • v) := by
  refine ⟨fun k => (if k = 0 then p else 0) + (if k = N then v else 0), 0, fun x => ?_⟩
  simp only [Pi.zero_apply, smul_zero, add_zero, smul_add, smul_ite, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_range]
  simp

lemma aff (φ : E → F)
    (h : ∀ p v : E, ∀ t ∈ Set.Icc (-1 : ℝ) 1, φ (p + t • v) = φ p + t • (φ (p + v) - φ p)) :
    ∃ A : E →ᵃ[ℝ] F, ∀ x, φ x = A x := by
  have hs1 : ∀ (t : ℝ) (v : E), t ∈ Set.Icc (-1 : ℝ) 1 → φ (t • v) - φ 0 = t • (φ v - φ 0) := by
    intro t v ht
    have := h 0 v t ht
    simp only [zero_add] at this
    rw [this]; abel
  have hs : ∀ (t : ℝ) (v : E), φ (t • v) - φ 0 = t • (φ v - φ 0) := by
    intro t v
    by_cases ht : |t| ≤ 1
    · exact hs1 t v (abs_le.1 ht)
    · have h1 : 1 < |t| := not_le.mp ht
      have h0 : t ≠ 0 := by rintro rfl; simp at h1; linarith
      have := hs1 t⁻¹ (t • v) (abs_le.1 (by rw [abs_inv]; exact inv_le_one_of_one_le₀ h1.le))
      rw [inv_smul_smul₀ h0] at this
      rw [this, smul_inv_smul₀ h0]
  have ha : ∀ x y : E, φ (x + y) - φ 0 = (φ x - φ 0) + (φ y - φ 0) := by
    intro x y
    have h1 := h ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x - y)) (-1) (by constructor <;> norm_num)
    have e1 : (1 / 2 : ℝ) • (x + y) + (-1 : ℝ) • (1 / 2 : ℝ) • (x - y) = y := by module
    have e2 : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by module
    rw [e1, e2] at h1
    have h2 := hs (1 / 2) (x + y)
    have h3 : φ ((1 / 2 : ℝ) • (x + y)) = φ 0 + (1 / 2 : ℝ) • (φ (x + y) - φ 0) := by rw [← h2]; abel
    rw [h3] at h1
    rw [h1]; module
  let L : E →ₗ[ℝ] F :=
    { toFun := fun x => φ x - φ 0
      map_add' := ha
      map_smul' := hs }
  refine ⟨L.toAffineMap + AffineMap.const ℝ E (φ 0), fun x => ?_⟩
  simp [L]

end K296846

open K296846 in
theorem OMA.solution : type_of% @OMA.S_mo_296846_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ N m φ p v hN h t ht
    exact seg N m φ p v hN h t ht
  · intro E F _ _ _ _ N φ hN
    constructor
    · intro h
      exact aff φ fun p v t ht => seg N N φ p v (by omega) (h _ (wave N hN p v)) t ht
    · rintro ⟨A, hA⟩ f ⟨a, b, hf⟩
      refine ⟨fun k => A.linear (a k) + (if k = 0 then A 0 else 0), fun k => A.linear (b k), fun x => ?_⟩
      have h1 : A (f x) = A.linear (f x) + A 0 := by
        have := A.map_vadd 0 (f x)
        simpa using this
      beta_reduce
      rw [hA, h1, hf x, map_sum]
      simp only [map_add, map_smul, smul_add, smul_ite, smul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_range]
      simp
      abel
  · intro N m h
    refine ⟨fun k => (if k = 0 then 1 / 2 else 0) + (if k = 2 * m then 1 / 2 else 0), 0, fun x => ?_⟩
    simp only [Pi.zero_apply, smul_zero, add_zero, smul_add, smul_ite, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega), Real.cos_sq]
    simp
    ring_nf
