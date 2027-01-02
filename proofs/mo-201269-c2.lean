import OMAStatements.S_mo_201269_c2
import Mathlib

namespace W2Cap201269

open OMA.S_mo_201269_c2 ComplexConjugate

theorem prim : IsPrimitiveRoot omega3 3 := by
  have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  unfold omega3
  simpa using this

noncomputable def psi (a : ZMod 3) : ℂ := omega3 ^ a.val

theorem pow_mod3 (m : ℕ) : omega3 ^ (m % 3) = omega3 ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, prim.pow_eq_one, one_pow, one_mul]

theorem psi_add (a b : ZMod 3) : psi (a + b) = psi a * psi b := by
  unfold psi
  rw [ZMod.val_add, pow_mod3, pow_add]

theorem psi_zero : psi 0 = 1 := by simp [psi]

theorem psi_conj (a : ZMod 3) : conj (psi a) = psi (-a) := by
  have hn : ‖psi a‖ = 1 := by
    unfold psi; rw [norm_pow, prim.norm'_eq_one (by norm_num), one_pow]
  rw [← Complex.inv_eq_conj hn]
  have : psi (-a) * psi a = 1 := by rw [← psi_add, neg_add_cancel, psi_zero]
  exact (eq_inv_of_mul_eq_one_left this).symm

theorem psi_sum (d : ZMod 3) : ∑ g : ZMod 3, psi (g * d) = if d = 0 then 3 else 0 := by
  have hs : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
    have := prim.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_assoc] using this
  have v1 : psi 1 = omega3 := by simp [psi, ZMod.val_one]
  have v2 : psi 2 = omega3 ^ 2 := by unfold psi; rfl
  have sum3 : ∀ f : ZMod 3 → ℂ, ∑ g, f g = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  have h22 : (2 : ZMod 3) * 2 = 1 := by decide
  rw [sum3]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 := by revert d; decide
  rcases hd with rfl | rfl | rfl
  · simp [psi_zero]; norm_num
  · simp only [mul_one, psi_zero, v1, v2, if_neg (show (1 : ZMod 3) ≠ 0 by decide)]
    linear_combination hs
  · simp only [zero_mul, one_mul, h22, psi_zero, v1, v2, if_neg (show (2 : ZMod 3) ≠ 0 by decide)]
    linear_combination hs

theorem char_eq {n : ℕ} (γ x : Fin n → ZMod 3) : charF3 γ x = ∏ i, psi (γ i * x i) := rfl

theorem char_add {n : ℕ} (γ x y : Fin n → ZMod 3) :
    charF3 γ (x + y) = charF3 γ x * charF3 γ y := by
  rw [char_eq, char_eq, char_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, mul_add, psi_add]

theorem char_conj {n : ℕ} (γ x : Fin n → ZMod 3) : conj (charF3 γ x) = charF3 γ (-x) := by
  rw [char_eq, char_eq, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [psi_conj, Pi.neg_apply, mul_neg]

theorem char_zero_left {n : ℕ} (x : Fin n → ZMod 3) : charF3 0 x = 1 := by
  rw [char_eq]; simp [psi_zero]

theorem char_sum {n : ℕ} (x : Fin n → ZMod 3) :
    ∑ γ : Fin n → ZMod 3, charF3 γ x = if x = 0 then (3 : ℂ) ^ n else 0 := by
  simp_rw [char_eq]
  rw [← Fintype.prod_sum (fun i g => psi (g * x i))]
  simp_rw [psi_sum]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The cube identity. -/
theorem cube_sum {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z) :
    ∑ γ : Fin n → ZMod 3, fHat A γ ^ 3 = ((3 : ℂ) ^ n)⁻¹ ^ 2 * A.card := by
  have e3 : ((3 ^ n : ℝ) : ℂ) = (3 : ℂ) ^ n := by push_cast; ring
  have hne : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hS : ∀ γ : Fin n → ZMod 3, (∑ x ∈ A, charF3 γ x) ^ 3 =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, charF3 γ (x + y + z) := by
    intro γ
    rw [pow_three]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [char_add, char_add]; ring
  have hT : ∀ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (if x + y + z = 0 then (3 : ℂ) ^ n else 0) = (3 : ℂ) ^ n := by
    intro x hx
    rw [Finset.sum_eq_single_of_mem x hx]
    · rw [Finset.sum_eq_single_of_mem x hx]
      · rw [if_pos]
        funext i
        simp only [Pi.add_apply, Pi.zero_apply]
        generalize x i = t
        revert t; decide
      · intro z hz hzx
        rw [if_neg]
        intro h0
        exact hzx ((hA x hx x hx z hz h0).2).symm
    · intro y hy hyx
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [if_neg]
      intro h0
      exact hyx ((hA x hx y hy z hz h0).1).symm
  unfold fHat
  simp_rw [mul_pow, e3, ← Finset.mul_sum, hS]
  rw [Finset.sum_comm]
  have : ∀ x ∈ A, ∑ γ : Fin n → ZMod 3, ∑ y ∈ A, ∑ z ∈ A, charF3 γ (x + y + z) = (3 : ℂ) ^ n := by
    intro x hx
    rw [Finset.sum_comm]
    rw [← hT x hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact char_sum _
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- Parseval. -/
theorem parseval {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    ∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = (A.card : ℝ) / (3 ^ n : ℝ) := by
  have e3 : ((3 ^ n : ℝ) : ℂ) = (3 : ℂ) ^ n := by push_cast; ring
  have hne : (3 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have key : ∑ γ : Fin n → ZMod 3, fHat A γ * conj (fHat A γ) = ((3 : ℂ) ^ n)⁻¹ * A.card := by
    have hS : ∀ γ : Fin n → ZMod 3, (∑ x ∈ A, charF3 γ x) * conj (∑ y ∈ A, charF3 γ y) =
        ∑ x ∈ A, ∑ y ∈ A, charF3 γ (x + -y) := by
      intro γ
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [char_add, char_conj]
    have hT : ∀ x ∈ A, ∑ y ∈ A, (if x + -y = 0 then (3 : ℂ) ^ n else 0) = (3 : ℂ) ^ n := by
      intro x hx
      rw [Finset.sum_eq_single_of_mem x hx]
      · rw [if_pos (add_neg_cancel x)]
      · intro y _ hyx
        rw [if_neg]
        intro h0
        exact hyx (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h0)).symm
    unfold fHat
    have hc : ∀ γ : Fin n → ZMod 3, ((3 ^ n : ℝ) : ℂ)⁻¹ * (∑ x ∈ A, charF3 γ x) *
        conj (((3 ^ n : ℝ) : ℂ)⁻¹ * ∑ x ∈ A, charF3 γ x) =
        ((3 : ℂ) ^ n)⁻¹ ^ 2 * ((∑ x ∈ A, charF3 γ x) * conj (∑ y ∈ A, charF3 γ y)) := by
      intro γ
      rw [map_mul, map_inv₀, Complex.conj_ofReal, e3]; ring
    simp_rw [hc, hS, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ x ∈ A, ∑ γ : Fin n → ZMod 3, ∑ y ∈ A, charF3 γ (x + -y) = (3 : ℂ) ^ n := by
      intro x hx
      rw [Finset.sum_comm, ← hT x hx]
      exact Finset.sum_congr rfl fun y _ => char_sum _
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have h2 : ∀ γ : Fin n → ZMod 3, fHat A γ * conj (fHat A γ) = ((‖fHat A γ‖ ^ 2 : ℝ) : ℂ) := by
    intro γ; rw [Complex.mul_conj']; push_cast; rfl
  simp_rw [h2] at key
  rw [← Complex.ofReal_sum] at key
  have : ((A.card : ℝ) / (3 ^ n : ℝ) : ℂ) = ((3 : ℂ) ^ n)⁻¹ * A.card := by
    push_cast; ring
  rw [← this] at key
  exact_mod_cast key

theorem fHat_zero {n : ℕ} (A : Finset (Fin n → ZMod 3)) :
    fHat A 0 = (((A.card : ℝ) / (3 ^ n : ℝ) : ℝ) : ℂ) := by
  unfold fHat
  simp_rw [char_zero_left]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast; ring

end W2Cap201269

open W2Cap201269 in
theorem OMA.solution : type_of% @OMA.S_mo_201269_c2.main := by
  intro n A hA c hc α Δ
  have hcube := cube_sum A hA
  have hpar := parseval A
  have hα0 : 0 ≤ α := by positivity
  have hsplit3 := Finset.add_sum_erase (Finset.univ : Finset (Fin n → ZMod 3))
    (fun γ => OMA.S_mo_201269_c2.fHat A γ ^ 3) (Finset.mem_univ 0)
  have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin n → ZMod 3))
    (fun γ => ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 2) (Finset.mem_univ 0)
  have h0 : OMA.S_mo_201269_c2.fHat A 0 = ((α : ℝ) : ℂ) := fHat_zero A
  have hfirst : ∑ γ : Fin n → ZMod 3, OMA.S_mo_201269_c2.fHat A γ ^ 3 = ((α / (3 ^ n : ℝ) : ℝ) : ℂ) := by
    rw [hcube]; push_cast; simp only [α]; push_cast; ring
  -- bound on the nonzero cube sum
  have hrest : α ^ 3 - α / (3 ^ n : ℝ) ≤
      ∑ γ ∈ Finset.univ.erase 0, ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 3 := by
    have e : ∑ γ ∈ Finset.univ.erase 0, OMA.S_mo_201269_c2.fHat A γ ^ 3 =
        (((α / (3 ^ n : ℝ)) - α ^ 3 : ℝ) : ℂ) := by
      have : ∑ γ ∈ Finset.univ.erase 0, OMA.S_mo_201269_c2.fHat A γ ^ 3 =
          ∑ γ : Fin n → ZMod 3, OMA.S_mo_201269_c2.fHat A γ ^ 3 - OMA.S_mo_201269_c2.fHat A 0 ^ 3 := by
        rw [← hsplit3]; ring
      rw [this, hfirst, h0]; push_cast; ring
    have hn := norm_sum_le (Finset.univ.erase 0) (fun γ => OMA.S_mo_201269_c2.fHat A γ ^ 3)
    rw [e, Complex.norm_real, Real.norm_eq_abs] at hn
    simp only [norm_pow] at hn
    have := neg_abs_le ((α / (3 ^ n : ℝ)) - α ^ 3)
    linarith
  have hrest2 : ∑ γ ∈ Finset.univ.erase 0, ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 2 ≤ α := by
    have : ‖OMA.S_mo_201269_c2.fHat A 0‖ ^ 2 ≥ 0 := by positivity
    have := hsplit2
    linarith
  have hfilt : (Finset.univ.erase (0 : Fin n → ZMod 3)).filter
      (fun γ => c * α ^ 2 ≤ ‖OMA.S_mo_201269_c2.fHat A γ‖) = Δ := by
    ext γ; simp [Δ, and_comm]
  have hsecond : ∀ η : ℝ, (∀ γ : Fin n → ZMod 3, γ ≠ 0 → ‖OMA.S_mo_201269_c2.fHat A γ‖ ≤ η) →
      (1 - c) * α ^ 3 - α / (3 ^ n : ℝ) ≤ (Δ.card : ℝ) * η ^ 3 := by
    intro η hη
    have hpt : ∀ γ ∈ Finset.univ.erase (0 : Fin n → ZMod 3),
        ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 3 ≤
          (if c * α ^ 2 ≤ ‖OMA.S_mo_201269_c2.fHat A γ‖ then η ^ 3 else 0) +
            c * α ^ 2 * ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 2 := by
      intro γ hγ
      have hγ0 : γ ≠ 0 := Finset.ne_of_mem_erase hγ
      set a := ‖OMA.S_mo_201269_c2.fHat A γ‖ with ha
      have ha0 : 0 ≤ a := norm_nonneg _
      split_ifs with h
      · have : a ^ 3 ≤ η ^ 3 := pow_le_pow_left₀ ha0 (hη γ hγ0) 3
        have : 0 ≤ c * α ^ 2 * a ^ 2 := by positivity
        linarith
      · push Not at h
        have : a ^ 3 = a * a ^ 2 := by ring
        rw [this, zero_add]
        exact mul_le_mul_of_nonneg_right h.le (by positivity)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt,
      ← Finset.mul_sum] at hsum
    have : c * α ^ 2 * ∑ γ ∈ Finset.univ.erase 0, ‖OMA.S_mo_201269_c2.fHat A γ‖ ^ 2 ≤
        c * α ^ 2 * α := mul_le_mul_of_nonneg_left hrest2 (by positivity)
    nlinarith
  refine ⟨hfirst, hsecond, ?_⟩
  intro K hK hn hη hsmall
  have h2 := hsecond (K * α / n) hη
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hαpos : 0 < α := by
    by_contra hneg
    have : α = 0 := le_antisymm (not_lt.mp hneg) hα0
    rw [this] at hsmall
    have : (0 : ℝ) < 2 / (3 ^ n : ℝ) := by positivity
    nlinarith
  have hb : α / (3 ^ n : ℝ) ≤ (1 - c) * α ^ 3 / 2 := by
    have := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ α / 2 by positivity)
    have e1 : α / 2 * (2 / (3 ^ n : ℝ)) = α / (3 ^ n : ℝ) := by field_simp
    have e2 : α / 2 * ((1 - c) * α ^ 2) = (1 - c) * α ^ 3 / 2 := by ring
    linarith
  have h3 : (1 - c) * α ^ 3 / 2 ≤ (Δ.card : ℝ) * (K * α / n) ^ 3 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (Δ.card : ℝ) * (K * α / n) ^ 3 = (Δ.card : ℝ) * (2 * K ^ 3) * α ^ 3 / (2 * (n : ℝ) ^ 3) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)] at h3
  have hα3 : 0 < α ^ 3 := by positivity
  nlinarith
