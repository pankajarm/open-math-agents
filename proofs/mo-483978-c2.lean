import OMAStatements.S_mo_483978_c2
import Mathlib

namespace P483978
open Polynomial OMA.S_mo_483978_c2

lemma wt_apply (μ : ℂ) (p : ℂ[X]) : wt μ p = μ • p + (2 : ℂ) • (X * derivative p) := by
  simp [wt]

lemma raise_apply (p : ℂ[X]) : raise p = X * p := by
  simp [raise]

lemma lower_apply (μ : ℂ) (p : ℂ[X]) :
    lower μ p = -(X * derivative (derivative p) + μ • derivative p) := by
  simp [lower]

lemma coeff_lower (μ : ℂ) (p : ℂ[X]) (j : ℕ) :
    (lower μ p).coeff j = -(((j : ℂ) + 1) * ((j : ℂ) + μ)) * p.coeff (j + 1) := by
  rw [lower_apply]
  rcases j with _ | i
  · simp [coeff_derivative]
  · simp only [coeff_neg, coeff_add, coeff_smul, coeff_X_mul, coeff_derivative, smul_eq_mul]
    push_cast
    ring

lemma rels (μ : ℂ) :
    wt μ ∘ₗ raise - raise ∘ₗ wt μ = (2 : ℂ) • raise ∧
    wt μ ∘ₗ lower μ - lower μ ∘ₗ wt μ = (-2 : ℂ) • lower μ ∧
    raise ∘ₗ lower μ - lower μ ∘ₗ raise = wt μ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun p => ?_ <;>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, wt_apply,
      raise_apply, lower_apply, derivative_mul, derivative_X, derivative_add, derivative_neg,
      smul_eq_C_mul, derivative_C, zero_mul, one_mul, zero_add, C_neg, C_ofNat, derivative_ofNat, mul_zero, add_zero] <;>
    ring

lemma irr_iff (μ : ℂ) : IrreducibleModule μ ↔ ∀ m : ℕ, μ ≠ -(m : ℂ) := by
  constructor
  · intro h m hm
    let W : Submodule ℂ ℂ[X] :=
      { carrier := {p | ∀ j ≤ m, p.coeff j = 0}
        add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
        zero_mem' := fun j _ => by simp
        smul_mem' := fun c p hp j hj => by simp [hp j hj] }
    have hmem : ∀ p, p ∈ W ↔ ∀ j ≤ m, p.coeff j = 0 := fun p => Iff.rfl
    have hr : ∀ v ∈ W, raise v ∈ W := by
      intro v hv
      rw [hmem] at hv ⊢
      intro j hj
      rw [raise_apply]
      rcases j with _ | i
      · simp
      · rw [coeff_X_mul]; exact hv i (by omega)
    have hl : ∀ v ∈ W, lower μ v ∈ W := by
      intro v hv
      rw [hmem] at hv ⊢
      intro j hj
      rw [coeff_lower]
      rcases Nat.lt_or_ge j m with hlt | hge
      · rw [hv (j + 1) (by omega)]; ring
      · have : j = m := le_antisymm hj hge
        subst this
        rw [hm]; ring
    rcases h W hr hl with h0 | h1
    · have : (X ^ (m + 1) : ℂ[X]) ∈ W := by
        rw [hmem]; intro j hj
        rw [coeff_X_pow]; simp; omega
      rw [h0, Submodule.mem_bot] at this
      exact pow_ne_zero _ X_ne_zero this
    · have : (1 : ℂ[X]) ∈ W := by rw [h1]; trivial
      have := (hmem 1).1 this 0 (Nat.zero_le _)
      simp at this
  · intro hμ W hr hl
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have key : ∀ n, ∀ p ∈ W, p ≠ 0 → p.natDegree = n → (1 : ℂ[X]) ∈ W := by
      intro n
      refine Nat.strong_induction_on n ?_
      intro n ih
      · intro p hp hp0 hdeg
        rcases n with _ | n
        · have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
          have hc : p.coeff 0 ≠ 0 := by
            intro h; apply hp0; rw [hpC, h, C_0]
          have h1 : (p.coeff 0)⁻¹ • p = 1 := by
            rw [hpC, smul_C, smul_eq_mul, coeff_C_zero, inv_mul_cancel₀ hc, C_1]
          rw [← h1]
          exact W.smul_mem _ hp
        · have hq := hl p hp
          have hlead : p.coeff (n + 1) ≠ 0 := by
            rw [← hdeg]; exact mt leadingCoeff_eq_zero.1 hp0
          have hqn : (lower μ p).coeff n ≠ 0 := by
            rw [coeff_lower]
            refine mul_ne_zero (neg_ne_zero.2 (mul_ne_zero ?_ ?_)) hlead
            · exact_mod_cast Nat.succ_ne_zero n
            · intro h; apply hμ n; linear_combination h
          have hq0 : lower μ p ≠ 0 := fun h => hqn (by rw [h, coeff_zero])
          have hdq : (lower μ p).natDegree ≤ n := by
            rw [natDegree_le_iff_coeff_eq_zero]
            intro N hN
            rw [coeff_lower, coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; norm_cast at hN ⊢; omega),
              mul_zero]
          exact ih _ (by omega) _ hq hq0 rfl
    have h1 := key _ p hp hp0 rfl
    have hXn : ∀ n : ℕ, (X ^ n : ℂ[X]) ∈ W := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ihn =>
        have := hr _ ihn
        rwa [raise_apply, ← pow_succ'] at this
    rw [Submodule.eq_top_iff']
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => exact W.add_mem ha hb
    | monomial n a =>
      rw [← smul_X_eq_monomial]
      exact W.smul_mem _ (hXn n)

lemma cover_iff (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
    (∀ m : ℕ, (n : ℂ) / d ≠ -(m : ℂ)) ↔ ¬ ((d : ℤ) ∣ n ∧ n ≤ 0) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  constructor
  · rintro h ⟨⟨k, hk⟩, hn⟩
    have hk0 : k ≤ 0 := by
      by_contra hc
      have : (0 : ℤ) < d * k := mul_pos (by exact_mod_cast hd) (by omega)
      omega
    apply h (-k).toNat
    rw [hk, div_eq_iff hd0]
    have : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have : (((-k).toNat : ℕ) : ℂ) = -(k : ℂ) := by exact_mod_cast this
    rw [this]; push_cast; ring
  · intro h m hm
    apply h
    rw [div_eq_iff hd0] at hm
    have : (n : ℂ) = ((-(m * d : ℤ)) : ℤ) := by push_cast; linear_combination hm
    have hn : n = -(m * d : ℤ) := by exact_mod_cast this
    refine ⟨⟨-(m : ℤ), by rw [hn]; ring⟩, ?_⟩
    rw [hn]
    have : (0 : ℤ) ≤ m * d := by positivity
    omega

end P483978

open Polynomial P483978 in
theorem OMA.solution : type_of% @OMA.S_mo_483978_c2.main := by
  refine ⟨fun μ => ?_, fun d n hd => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := rels μ
    refine ⟨h1, h2, h3, ?_, ?_, ?_, irr_iff μ⟩
    · simp [lower_apply]
    · simp [wt_apply]
    · intro j
      rw [wt_apply, derivative_X_pow]
      simp only [smul_eq_C_mul]
      rcases j with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        simp only [C_add, C_mul, C_ofNat, C_1, C_eq_natCast]
        ring
  · rw [irr_iff]
    exact cover_iff d n hd
