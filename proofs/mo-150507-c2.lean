import OMAStatements.S_mo_150507_c2
import Mathlib

namespace OMA.S_mo_150507_c2
open NumberField
lemma tame_iff (f m : ℕ) (K : Type) [Field K] [NumberField K] [hK : IsCyclotomicExtension {m} ℚ K]
    (hm : 1 ≤ m) :
    TameOver f K ↔ Squarefree m ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ∣ f := by
  have hm0 : m ≠ 0 := by omega
  haveI : NeZero m := ⟨hm0⟩
  constructor
  · intro h
    have key : ∀ p : ℕ, p.Prime → p ∣ m → ∃ k m', m = p ^ (k + 1) * m' ∧ ¬ p ∣ m' ∧
        (¬ p ∣ f → p ^ k * (p - 1) = 1) ∧ ¬ p ∣ p ^ k * (p - 1) := by
      intro p hp hd
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨e, m', hm', he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
      cases e with
      | zero => simp at he; exact absurd (he ▸ hd) hm'
      | succ k =>
        haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
        obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
          (Ideal.span {(p : ℤ)})
        haveI := hP.isPrime
        have h1 := h p hp P inferInstance hl
        rw [IsCyclotomicExtension.Rat.ramificationIdx_eq m K P he hm'] at h1
        exact ⟨k, m', he, hm', h1⟩
    constructor
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hd
      obtain ⟨k, m', h1, h2, h3, h4⟩ := key p hp (dvd_trans (dvd_mul_right p p) hd)
      cases k with
      | zero =>
        rw [h1, zero_add, pow_one] at hd
        exact h2 (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
      | succ k => exact h4 ⟨p ^ k * (p - 1), by ring⟩
    · intro p hp hp2 hd
      by_contra hf
      obtain ⟨k, m', h1, h2, h3, h4⟩ := key p hp hd
      have := Nat.eq_one_of_mul_eq_one_left (h3 hf)
      have := hp.two_le
      omega
  · rintro ⟨hs, ho⟩ p hp P hP hl
    haveI : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ m
    · obtain ⟨m', he⟩ := hd
      have hm' : ¬ p ∣ m' := by
        rintro ⟨c, rfl⟩
        have := hs p ⟨c, by rw [he]; ring⟩
        exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)
      have he' : m = p ^ (0 + 1) * m' := by simpa using he
      rw [IsCyclotomicExtension.Rat.ramificationIdx_eq m K P he' hm']
      have h2 := hp.two_le
      constructor
      · intro hf
        by_cases hp2 : p = 2
        · subst hp2; norm_num
        · exact absurd (ho p hp hp2 ⟨m', he⟩) hf
      · rw [pow_zero, one_mul]
        intro hdv
        have := Nat.le_of_dvd (by omega) hdv
        omega
    · rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hd]
      exact ⟨fun _ => rfl, fun h => hp.one_lt.ne' (Nat.dvd_one.1 h)⟩

lemma rad_sq (f : ℕ) : Squarefree (rad f) := by
  unfold rad
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
  simp only [Function.onFun]
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).2 hpq

lemma dvd_rad {f p : ℕ} (hf : 1 ≤ f) (hp : p.Prime) : p ∣ rad f ↔ p ∣ f := by
  unfold rad
  constructor
  · intro h; exact h.trans (Nat.prod_primeFactors_dvd f)
  · intro h; exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, h, by omega⟩)

lemma dvd_two_rad {f m : ℕ} (hf : 1 ≤ f) (hs : Squarefree m)
    (ho : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ m → p ∣ f) : m ∣ Nat.lcm 2 (rad f) := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  by_cases h2 : p = 2
  · subst h2; exact Nat.dvd_lcm_left _ _
  · exact ((dvd_rad hf hp').2 (ho p hp' h2 (Nat.dvd_of_mem_primeFactors hp))).trans (Nat.dvd_lcm_right _ _)

lemma exists_root (r m : ℕ) (L : Type) [Field L] [CharZero L] (hr : Squarefree r) (ζ : L)
    (h : IsPrimitiveRoot ζ r) (hm : m ≠ 0) (hd : m ∣ Nat.lcm 2 r) : ∃ ξ : L, IsPrimitiveRoot ξ m := by
  have h2 : IsPrimitiveRoot (-1 : L) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have hξ := IsPrimitiveRoot.pow_mul_pow_lcm h2 h (by norm_num) hr.ne_zero
  obtain ⟨c, hc⟩ := hd
  exact ⟨_, hξ.pow (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by norm_num) hr.ne_zero)) (by rw [hc]; exact mul_comm _ _)⟩

theorem mainP : type_of% @main := by
  intro f hf
  refine ⟨fun m K _ _ _ hm => tame_iff f m K hm, ?_⟩
  intro L _ _ _
  have hr : 1 ≤ rad f := Nat.one_le_iff_ne_zero.2 (rad_sq f).ne_zero
  haveI : NeZero (rad f) := ⟨(rad_sq f).ne_zero⟩
  refine ⟨(tame_iff f (rad f) L hr).2 ⟨rad_sq f, fun p hp _ h => (dvd_rad hf hp).1 h⟩,
    ⟨IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (by omega))⟩, ?_⟩
  intro m K _ _ _ hm hK
  obtain ⟨hs, ho⟩ := (tame_iff f m K hm).1 hK
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ : L, IsPrimitiveRoot ξ m :=
    exists_root (rad f) m L (rad_sq f) _ (IsCyclotomicExtension.zeta_spec (rad f) ℚ L) (by omega)
      (dvd_two_rad hf hs ho)
  haveI := IsCyclotomicExtension.isSplittingField_X_pow_sub_one m ℚ K
  refine ⟨Polynomial.IsSplittingField.lift K (Polynomial.X ^ m - 1 : Polynomial ℚ) ?_⟩
  have := Polynomial.X_pow_sub_one_splits hξ
  simpa using this

end OMA.S_mo_150507_c2

theorem OMA.solution : type_of% @OMA.S_mo_150507_c2.main := @OMA.S_mo_150507_c2.mainP
