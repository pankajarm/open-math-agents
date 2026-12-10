import OMAStatements.S_arxiv_1801_01942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01942.main := by
  intro V _ _ _ p X l hp hXp hl
  set N := OMA.S_arxiv_1801_01942.cyclicNorm p X with hNdef
  have hXN : X * N = N := by
    have h := mul_geom_sum X p
    rw [hNdef, OMA.S_arxiv_1801_01942.cyclicNorm]
    rw [sub_mul, one_mul, hXp, sub_self, sub_eq_zero] at h
    exact h
  have hXlN : ∀ k : ℕ, X ^ k * N = N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hXN, ih]
  -- Bezout
  obtain ⟨m, hm⟩ : ∃ m : ℕ, l * m % p = 1 := by
    have := Nat.exists_mul_mod_eq_one_of_coprime hl hp
    obtain ⟨m, _, hm⟩ := this
    exact ⟨m, hm⟩
  have hpow : ∀ k : ℕ, X ^ k = X ^ (k % p) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hXp, one_pow, one_mul]
  have hXlm : (X ^ l) ^ m = X := by
    rw [← pow_mul, hpow, hm, pow_one]
  have hY : ∀ r : ℕ, X ^ r - 1 = (X ^ l - 1) * ((∑ i ∈ Finset.range m, (X ^ l) ^ i) *
      ∑ i ∈ Finset.range r, X ^ i) := by
    intro r
    rw [← mul_assoc, mul_geom_sum, hXlm, mul_geom_sum]
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  refine ⟨?_, ?_⟩
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      rw [LinearMap.sub_apply, Module.End.one_apply, ← Module.End.mul_apply, hXlN, sub_self]
    · intro hv
      have hv1 : (X ^ l) v = v := by rw [LinearMap.sub_apply, sub_eq_zero] at hv; simpa using hv
      have hvk : ∀ k : ℕ, ((X ^ l) ^ k) v = v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Module.End.mul_apply, hv1, ih]
      have hXv : X v = v := by rw [← hXlm]; exact hvk m
      have hXrv : ∀ r : ℕ, (X ^ r) v = v := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ, Module.End.mul_apply, hXv, ih]
      have hNv : N v = (p : ℂ) • v := by
        rw [hNdef, OMA.S_arxiv_1801_01942.cyclicNorm, LinearMap.sum_apply]
        simp only [hXrv, Finset.sum_const, Finset.card_range]
        rw [Nat.cast_smul_eq_nsmul]
      refine ⟨((p : ℂ)⁻¹) • v, ?_⟩
      rw [map_smul, hNv, smul_smul, inv_mul_cancel₀ hpne, one_smul]
  · ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, rfl⟩
      have hNX : N * (X ^ l - 1) = 0 := by
        have hc : Commute N (X ^ l - 1) := by
          rw [hNdef, OMA.S_arxiv_1801_01942.cyclicNorm]
          refine Commute.sub_right ?_ (Commute.one_right _)
          exact Commute.sum_left _ _ _ (fun i _ => (Commute.pow_pow_self X i l))
        rw [hc.eq, sub_mul, hXlN, one_mul, sub_self]
      rw [← Module.End.mul_apply, hNX, LinearMap.zero_apply]
    · intro hv
      have key : ∀ r : ℕ, (1 - X ^ r) v ∈ LinearMap.range (X ^ l - 1) := by
        intro r
        rw [show (1 : Module.End ℂ V) - X ^ r = (X ^ l - 1) * -((∑ i ∈ Finset.range m, (X ^ l) ^ i) *
            ∑ i ∈ Finset.range r, X ^ i) by rw [mul_neg, ← hY]; abel]
        rw [Module.End.mul_apply]
        exact LinearMap.mem_range_self _ _
      have hsum : (p : ℂ) • v = ∑ r ∈ Finset.range p, (1 - X ^ r) v := by
        have : N v = 0 := hv
        rw [hNdef, OMA.S_arxiv_1801_01942.cyclicNorm, LinearMap.sum_apply] at this
        simp only [LinearMap.sub_apply, Module.End.one_apply, Finset.sum_sub_distrib, this,
          Finset.sum_const, Finset.card_range, sub_zero]
        rw [Nat.cast_smul_eq_nsmul]
      have hmem : (p : ℂ) • v ∈ LinearMap.range (X ^ l - 1) := by
        rw [hsum]
        exact Submodule.sum_mem _ (fun r _ => key r)
      have := Submodule.smul_mem _ ((p : ℂ)⁻¹) hmem
      rw [smul_smul, inv_mul_cancel₀ hpne, one_smul] at this
      exact this
