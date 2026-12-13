import OMAStatements.S_mo_491075
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

theorem x212e_part1 (K : Type) [Field K] (d : ℕ) (S : Set K) (hS : S.Infinite)
    (P : MvPolynomial (Fin d) K)
    (h : ∀ x : Fin d → K, (∀ i, x i ∈ S) → MvPolynomial.eval x P = 0) : P = 0 := by
  obtain ⟨T, hTS, hT⟩ := hS.exists_subset_card_eq (P.totalDegree + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => T) ?_ ?_
  · intro i
    rw [hT]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree P i)
  · intro x hx
    exact h x fun i => hTS (hx i)

theorem x212e_pow_sub_one {K : Type} [NormedField K]
    (hu : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (z : K) (hz : ‖z‖ = 1) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ ‖z - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : z ^ (k + 1) - 1 = z * (z ^ k - 1) + (z - 1) := by ring
    rw [e]
    refine (hu _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul, hz, one_mul]; exact ih

theorem x212e_norm_one {K : Type} [NormedField K] (z : K) (m : ℕ) (hm : m ≠ 0) (h : z ^ m = 1) :
    ‖z‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).mp this

theorem x212e_part2 (p : ℕ) [hp : Fact p.Prime] (K : Type) [NormedField K]
    (hu : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ζ₁ ζ₂ : K) (a b : ℕ) (h1 : ζ₁ ^ (p ^ a) = 1) (h2 : ζ₂ ^ (p ^ b) = 1) (hne : ζ₁ ≠ ζ₂) :
    (p : ℝ)⁻¹ ≤ ‖ζ₁ - ζ₂‖ ^ (p - 1) := by
  classical
  have pp := hp.out
  have hp0 : p ≠ 0 := pp.ne_zero
  have n1 := x212e_norm_one ζ₁ _ (pow_ne_zero a hp0) h1
  have n2 := x212e_norm_one ζ₂ _ (pow_ne_zero b hp0) h2
  have z2 : ζ₂ ≠ 0 := by intro h; rw [h, norm_zero] at n2; exact zero_ne_one n2
  set ζ := ζ₁ / ζ₂ with hζ
  have nz : ‖ζ‖ = 1 := by rw [hζ, norm_div, n1, n2, div_one]
  have hz1 : ζ ≠ 1 := by
    intro h; apply hne; rw [hζ, div_eq_one_iff_eq z2] at h; exact h
  have hdist : ‖ζ₁ - ζ₂‖ = ‖ζ - 1‖ := by
    have : ζ₁ - ζ₂ = ζ₂ * (ζ - 1) := by rw [hζ]; field_simp
    rw [this, norm_mul, n2, one_mul]
  have hex : ∃ n, ζ ^ (p ^ n) = 1 := by
    refine ⟨a + b, ?_⟩
    rw [hζ, div_pow, pow_add, pow_mul, h1, one_pow, mul_comm, pow_mul, h2, one_pow, div_one]
  set n := Nat.find hex with hn
  have hnspec : ζ ^ (p ^ n) = 1 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [h, pow_zero, pow_one] at hnspec; exact hz1 hnspec
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  set η := ζ ^ (p ^ m) with hη
  have hηp : η ^ p = 1 := by
    rw [hη, ← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hm]; exact hnspec
  have hη1 : η ≠ 1 := by
    have := Nat.find_min hex (show m < n by omega)
    exact this
  have hord : orderOf η = p := orderOf_eq_prime hηp hη1
  have hprim : IsPrimitiveRoot η ((p - 1) + 1) := by
    rw [Nat.sub_add_cancel pp.one_le, ← hord]; exact IsPrimitiveRoot.orderOf η
  have hprod := hprim.prod_one_sub_pow_eq_order
  have hcast : ((p - 1 : ℕ) : K) + 1 = (p : K) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pp.one_le]
  rw [hcast] at hprod
  have hηle : ‖η - 1‖ ≤ ‖ζ - 1‖ := x212e_pow_sub_one hu ζ nz _
  have nη : ‖η‖ = 1 := by rw [hη, norm_pow, nz, one_pow]
  have key : ‖(p : K)‖ ≤ ‖η - 1‖ ^ (p - 1) := by
    rw [← hprod, norm_prod]
    calc ∏ k ∈ Finset.range (p - 1), ‖1 - η ^ (k + 1)‖
        ≤ ∏ _k ∈ Finset.range (p - 1), ‖η - 1‖ := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
          rw [norm_sub_rev]; exact x212e_pow_sub_one hu η nη _
      _ = ‖η - 1‖ ^ (p - 1) := by rw [Finset.prod_const, Finset.card_range]
  rw [hdist, ← hpn]
  exact key.trans (pow_le_pow_left₀ (norm_nonneg _) hηle _)

theorem OMA.solution : type_of% @OMA.S_mo_491075.main := by
  refine ⟨fun K _ d S hS P h => x212e_part1 K d S hS P h, ?_⟩
  intro p _ K _ hu hpn _ ζ₁ ζ₂ a b h1 h2 hne
  exact x212e_part2 p K hu hpn ζ₁ ζ₂ a b h1 h2 hne
