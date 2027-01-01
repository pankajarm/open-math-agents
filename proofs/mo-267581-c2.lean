import OMAStatements.S_mo_267581_c2
import Mathlib

namespace W5_267581

lemma pow_pred_mul {n : ℕ} (hn : 1 ≤ n) (a : ℂ) : a ^ (n - 1) * a = a ^ n := by
  rw [← pow_succ, Nat.sub_add_cancel hn]

lemma prod_erase_mul {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, x j) * x i = ∏ j, x j :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

end W5_267581

open W5_267581 in
theorem OMA.solution : type_of% @OMA.S_mo_267581_c2.main := by
  intro n hn l x
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : 1 ≤ n := by omega
  constructor
  · rintro ⟨hx, -, hd⟩
    set P := ∏ j, x j with hP
    have hpow : ∀ i, x i ^ n = l * P := by
      intro i
      have h : (n : ℂ) * x i ^ (n - 1) * x i = n * l * (∏ j ∈ Finset.univ.erase i, x j) * x i := by
        rw [hd i]
      rw [mul_assoc, pow_pred_mul hn1, mul_assoc, prod_erase_mul] at h
      rw [mul_assoc] at h
      exact mul_left_cancel₀ hn0 h
    have hlP : l * P ≠ 0 := by
      intro h0
      apply hx
      funext i
      have := hpow i
      rw [h0] at this
      exact pow_eq_zero_iff (by omega) |>.mp this
    have hxi : ∀ i, x i ≠ 0 := by
      intro i h0
      have := hpow i
      rw [h0, zero_pow (by omega)] at this
      exact hlP this.symm
    let i0 : Fin n := ⟨0, by omega⟩
    refine ⟨x i0, hxi i0, fun i => x i / x i0, fun i => ?_, ?_, ?_⟩
    · rw [div_pow, hpow, hpow, div_self hlP]
    · rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← hP, hpow i0, mul_div_assoc']
      exact div_self hlP
    · funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hxi i0]
  · rintro ⟨c, hc, ζ, hζ, hl, rfl⟩
    have hζ0 : ∀ i, ζ i ≠ 0 := by
      intro i h0
      have := hζ i
      rw [h0, zero_pow (by omega)] at this
      exact zero_ne_one this
    have hprod : ∏ i, (c • ζ) i = c ^ n * ∏ i, ζ i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine ⟨?_, ?_, fun i => ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact mul_ne_zero hc (hζ0 _) this
    · rw [hprod]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hζ, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (n : ℂ) * c ^ n = n * c ^ n * (l * ∏ i, ζ i) := by rw [hl, mul_one]
        _ = n * l * (c ^ n * ∏ i, ζ i) := by ring
    · apply mul_right_cancel₀ (hζ0 i)
      have e1 : (n : ℂ) * (c • ζ) i ^ (n - 1) * ζ i = n * c ^ (n - 1) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_pow, mul_assoc, mul_assoc, pow_pred_mul hn1, hζ, mul_one]
      have e2 : (n : ℂ) * l * (∏ j ∈ Finset.univ.erase i, (c • ζ) j) * ζ i =
          n * c ^ (n - 1) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        calc (n : ℂ) * l * (c ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, ζ j) * ζ i
            = n * c ^ (n - 1) * (l * ((∏ j ∈ Finset.univ.erase i, ζ j) * ζ i)) := by ring
          _ = n * c ^ (n - 1) := by rw [prod_erase_mul, hl, mul_one]
      rw [e1, e2]
