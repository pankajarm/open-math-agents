import OMAStatements.S_mo_225612_c2
import Mathlib

namespace W4fMo225612

open OMA.S_mo_225612_c2

theorem crt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ∀ p : ℕ, ZMod p) :
    ∃ x : ℕ, ∀ p ∈ P, (x : ZMod p) = a p := by
  have hc : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime (fun p => p)) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (fun p => (a p).val) (fun p => p) P
    (fun p hp => (hP p hp).ne_zero) hc
  refine ⟨x, fun p hp => ?_⟩
  have : NeZero p := ⟨(hP p hp).ne_zero⟩
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx p hp), ZMod.natCast_zmod_val]

theorem lift (M x y : ℕ) (hx : 0 < x) (hy : ∀ q : ℕ, q.Prime → q ∣ M → q ∣ x → ¬ q ∣ y) : ∃ k : ℕ, 0 < k ∧ Nat.Coprime x (y + k * M) := by
  refine ⟨∏ q ∈ x.primeFactors with ¬ q ∣ y, q, ?_, ?_⟩
  · exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  · refine Nat.Coprime.symm (Nat.coprime_of_dvd fun q hq h1 h2 => ?_)
    by_cases hqy : q ∣ y
    · have h3 := (Nat.dvd_add_right hqy).mp h1
      rcases (hq.dvd_mul).mp h3 with h | h
      · obtain ⟨t, ht, hqt⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
        rw [Finset.mem_filter] at ht
        rw [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors ht.1)).mp hqt] at hqy
        exact ht.2 hqy
      · exact hy q hq h h2 hqy
    · have : q ∣ ∏ q ∈ x.primeFactors with ¬ q ∣ y, q :=
        Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hq, h2, hx.ne'⟩, hqy⟩)
      exact hqy ((Nat.dvd_add_left (this.mul_right M)).mp h1)

theorem prod_zero {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) : ((∏ q ∈ P, q : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem _ hp)

theorem infinite (P : Finset ℕ) (a b : ∀ p : ℕ, ZMod p) (hP : ∀ p ∈ P, p.Prime)
    (hab : ∀ p ∈ P, ¬ (a p = 0 ∧ b p = 0)) : (Through P a b).Infinite := by
  obtain ⟨x, hx⟩ := crt P hP a
  obtain ⟨y, hy⟩ := crt P hP b
  have hM : 0 < ∏ q ∈ P, q := Finset.prod_pos fun q hq => (hP q hq).pos
  have hxt : ∀ t : ℕ, ∀ p ∈ P, ((x + (t + 1) * ∏ q ∈ P, q : ℕ) : ZMod p) = a p := by
    intro t p hp
    rw [Nat.cast_add, Nat.cast_mul, prod_zero hp, mul_zero, add_zero, hx p hp]
  have key : ∀ t : ℕ, ∃ k : ℕ, 0 < k ∧
      Nat.Coprime (x + (t + 1) * ∏ q ∈ P, q) (y + k * ∏ q ∈ P, q) := by
    intro t
    refine lift _ _ _ (by positivity) (fun q hq hqM hqx hqy => ?_)
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqM
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hP p hp)).mp hqp
    refine hab q hp ⟨?_, ?_⟩
    · rw [← hxt t q hp]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hqx
    · rw [← hy q hp]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hqy
  choose k hk hco using key
  refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ =>
    (((x + (t + 1) * ∏ q ∈ P, q : ℕ) : ℤ), ((y + k t * ∏ q ∈ P, q : ℕ) : ℤ))) ?_ ?_
  · intro s t h
    have h1 := Int.ofNat_inj.mp (congrArg Prod.fst h)
    have h2 := Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h1)
    omega
  · intro t
    refine ⟨⟨Nat.isCoprime_iff_coprime.mpr (hco t), Or.inl ?_⟩, fun p hp => ?_⟩
    · have := Nat.mul_pos (hk t) hM
      exact Int.natCast_pos.mpr (by omega : 0 < y + k t * ∏ q ∈ P, q)
    · simp only [Int.cast_natCast]
      rw [hxt t p hp, Nat.cast_add, Nat.cast_mul, prod_zero hp, mul_zero, add_zero, hy p hp,
        mul_comm]

theorem count (P : Finset ℕ) (a : ∀ p : ℕ, ZMod p) (hP : ∀ p ∈ P, p.Prime) (H : ℕ) :
    {x : ℕ | x < H * ∏ p ∈ P, p ∧ ∀ p ∈ P, (x : ZMod p) = a p}.ncard = H := by
  obtain ⟨x, hx⟩ := crt P hP a
  set M := ∏ q ∈ P, q with hMd
  have hM : 0 < M := Finset.prod_pos fun q hq => (hP q hq).pos
  have hcop : ∀ z : ℕ, (∀ p ∈ P, (z : ZMod p) = a p) ↔ z ≡ x [MOD M] := by
    intro z
    constructor
    · intro h
      rw [Nat.modEq_iff_dvd]
      have : ((M : ℕ) : ℤ) = ∏ p ∈ P, (p : ℤ) := by rw [hMd]; push_cast; rfl
      rw [this]
      refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
      · intro p hp q hq hne
        exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne)
      · rw [← Nat.modEq_iff_dvd, ← ZMod.natCast_eq_natCast_iff, h p hp, hx p hp]
    · intro h p hp
      rw [← hx p hp, ZMod.natCast_eq_natCast_iff]
      exact h.of_dvd (Finset.dvd_prod_of_mem _ hp)
  have hset : {z : ℕ | z < H * M ∧ ∀ p ∈ P, (z : ZMod p) = a p} =
      ((Finset.range H).image fun t => x % M + M * t : Finset ℕ) := by
    ext z
    rw [Set.mem_ofPred_eq, hcop]
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨z / M, (Nat.div_lt_iff_lt_mul hM).mpr h1, ?_⟩
      rw [← h2]; exact Nat.mod_add_div z M
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · have := Nat.mod_lt x hM
        calc x % M + M * t < M + M * t := by omega
          _ = (t + 1) * M := by ring
          _ ≤ H * M := Nat.mul_le_mul_right _ ht
      · unfold Nat.ModEq; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_range]
  intro s t h
  exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)

end W4fMo225612

open W4fMo225612 OMA.S_mo_225612_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_225612_c2.main := by
  intro P a b hP hab
  refine ⟨fun H => ?_, infinite P a b hP hab, count P a hP⟩
  refine ((Set.finite_Icc (-H) H).prod (Set.finite_Icc (-H) H)).subset ?_
  rintro s ⟨-, h1, h2⟩
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩
