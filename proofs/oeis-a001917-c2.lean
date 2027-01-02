import OMAStatements.S_oeis_a001917_c2
import Mathlib

/-!
Proof of the A001917 edition.
(i) is the merged parent disproof (credited on lefttosolve.com to @eliayousf, PR #13669 of
lefttosolve2/open-math-agents), copied verbatim as `OMA.A001917Proof.parent_main`, except that
it opens the edition's namespace and states the negated parent `main` written out instead of
`type_of% @OMA.S_oeis_a001917.main`. Its own header line follows.
(ii)-(v) are this edition's own argument, in `A001917c2Claim`; they use no parent lemma.
-/

-- First solution: @eliayousf. Previous shorter proof: @claude.
-- A single upper bound on the order modulo 1093² suffices; no exact orders are needed.
open OMA.S_oeis_a001917_c2 in
theorem OMA.A001917Proof.parent_main : ¬ ∀ p k : ℕ, p.Prime → p ≠ 2 → 0 < k →
    k * primeTerm p = cosets (p^k) := by
  intro h
  have hp : Nat.Prime 1093 := by norm_num
  have cast_pow (m e : ℕ) : (2 : ZMod m)^e = 1 ↔ 2^e % m = 1 % m := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_eq_natCast_iff' (2^e) 1 m
  have he := (cast_pow (1093^2) 364).2 (by decide +kernel)
  have ho := orderOf_le_of_pow_eq_one (by decide : 0 < 364) he
  have hz := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one he) (by decide : 0 < 364)
  have hl : 3279 ≤ (1093^2).totient / orderOf (2 : ZMod (1093^2)) := by
    rw [Nat.le_div_iff_mul_le hz, Nat.totient_prime_pow hp two_pos]
    norm_num
    omega
  have hs := Finset.single_le_sum (fun d _ => Nat.zero_le (d.totient / orderOf (2 : ZMod d)))
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hp.pos 2).ne'⟩,
      one_lt_pow₀ hp.one_lt two_ne_zero⟩)
  rw [← cosets, ← h 1093 2 hp (by decide) (by decide)] at hs
  have hu : primeTerm 1093 ≤ 1092 := Nat.div_le_self _ _
  omega

namespace A001917c2Claim

open OMA.S_oeis_a001917_c2

theorem ord_dvd_iff (N m : ℕ) : orderOf (2 : ZMod N) ∣ m ↔ N ∣ 2 ^ m - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  have h1 : (2 : ZMod N) ^ m = ((2 ^ m : ℕ) : ZMod N) := by push_cast; rfl
  rw [h1, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ZMod.natCast_eq_natCast_iff,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' (Nat.one_le_two_pow)]

section
variable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
include hp hp2

theorem two_ne_zero' : (2 : ZMod p) ≠ 0 := by
  have := Fact.mk hp
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

theorem d_dvd : orderOf (2 : ZMod p) ∣ p - 1 := by
  have := Fact.mk hp
  exact ZMod.orderOf_dvd_card_sub_one (two_ne_zero' hp hp2)

theorem d_pos : 0 < orderOf (2 : ZMod p) :=
  Nat.pos_of_dvd_of_pos (d_dvd hp hp2) (by have := hp.two_le; omega)

omit hp hp2 in
theorem p_dvd_d : p ∣ 2 ^ orderOf (2 : ZMod p) - 1 := (ord_dvd_iff p _).1 dvd_rfl

theorem not_dvd_two_pow (n : ℕ) : ¬ p ∣ 2 ^ n := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h))

/-- Lifting the exponent: v_p(2^(d t) - 1) = v_p(2^d - 1) + v_p(t). -/
theorem lte (t : ℕ) (ht : t ≠ 0) :
    padicValNat p (2 ^ (orderOf (2 : ZMod p) * t) - 1) =
      padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) + padicValNat p t := by
  have := Fact.mk hp
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h := padicValNat.pow_sub_pow (x := 2 ^ orderOf (2 : ZMod p)) (y := 1) hodd
    (Nat.one_lt_two_pow (d_pos hp hp2).ne') (p_dvd_d (p := p)) (not_dvd_two_pow hp hp2 _) ht
  rwa [one_pow, ← pow_mul] at h

theorem e_pos : 1 ≤ padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) := by
  have := Fact.mk hp
  have hne : 2 ^ orderOf (2 : ZMod p) - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow (d_pos hp hp2).ne'; omega
  exact (padicValNat_dvd_iff_le hne).1 (by simpa using p_dvd_d (p := p))

/-- `p` is a Wieferich prime exactly when `p^2 ∣ 2^d - 1`, `d` the order of `2` mod `p`. -/
theorem wief_iff : p ^ 2 ∣ 2 ^ (p - 1) - 1 ↔ 2 ≤ padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) := by
  have := Fact.mk hp
  obtain ⟨t, ht⟩ := d_dvd hp hp2
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; omega
  have htp : ¬ p ∣ t := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h
    have : t ≤ p - 1 := by
      rw [ht]; exact Nat.le_mul_of_pos_left t (d_pos hp hp2)
    omega
  have hne : 2 ^ (p - 1) - 1 ≠ 0 := by have := Nat.one_lt_two_pow hp1.ne'; omega
  rw [padicValNat_dvd_iff_le hne, ht, lte hp hp2 t ht0, padicValNat.eq_zero_of_not_dvd htp]
  simp

/-- The order of `2` modulo `p^(i+1)` divides `d * p^i`. -/
theorem ord_dvd_upper (i : ℕ) : orderOf (2 : ZMod (p ^ (i + 1))) ∣ orderOf (2 : ZMod p) * p ^ i := by
  have := Fact.mk hp
  rw [ord_dvd_iff]
  have hpos : 0 < orderOf (2 : ZMod p) * p ^ i := Nat.mul_pos (d_pos hp hp2) (pow_pos hp.pos i)
  have hne : 2 ^ (orderOf (2 : ZMod p) * p ^ i) - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow hpos.ne'; omega
  rw [padicValNat_dvd_iff_le hne, lte hp hp2 _ (pow_pos hp.pos i).ne', padicValNat.prime_pow]
  have := e_pos hp hp2; omega

theorem ord_pos (i : ℕ) : 0 < orderOf (2 : ZMod (p ^ (i + 1))) :=
  Nat.pos_of_dvd_of_pos (ord_dvd_upper hp hp2 i) (Nat.mul_pos (d_pos hp hp2) (pow_pos hp.pos i))

/-- For a non-Wieferich prime the order of `2` modulo `p^(i+1)` is exactly `d * p^i`. -/
theorem ord_eq_of_e (he : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1) (i : ℕ) :
    orderOf (2 : ZMod (p ^ (i + 1))) = orderOf (2 : ZMod p) * p ^ i := by
  have := Fact.mk hp
  apply Nat.dvd_antisymm (ord_dvd_upper hp hp2 i)
  have hmain : p ^ (i + 1) ∣ 2 ^ orderOf (2 : ZMod (p ^ (i + 1))) - 1 := (ord_dvd_iff _ _).1 dvd_rfl
  have hd : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p ^ (i + 1))) :=
    (ord_dvd_iff _ _).2 ((dvd_pow_self p (Nat.succ_ne_zero i)).trans hmain)
  obtain ⟨t, ht⟩ := hd
  have ho0 := ord_pos hp hp2 i
  rw [ht] at hmain ho0 ⊢
  have ht0 : t ≠ 0 := by rintro rfl; simp at ho0
  have hne : 2 ^ (orderOf (2 : ZMod p) * t) - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow ho0.ne'; omega
  rw [padicValNat_dvd_iff_le hne, lte hp hp2 t ht0, he] at hmain
  exact Nat.mul_dvd_mul_left _ ((padicValNat_dvd_iff_le ht0).2 (by omega))

theorem ord_two_dvd (he : 2 ≤ padicValNat p (2 ^ orderOf (2 : ZMod p) - 1)) :
    orderOf (2 : ZMod (p ^ 2)) ∣ orderOf (2 : ZMod p) := by
  have := Fact.mk hp
  rw [ord_dvd_iff]
  have hne : 2 ^ orderOf (2 : ZMod p) - 1 ≠ 0 := by
    have := Nat.one_lt_two_pow (d_pos hp hp2).ne'; omega
  exact (padicValNat_dvd_iff_le hne).2 he

omit hp2 in
theorem cosets_eq (k : ℕ) :
    cosets (p ^ k) = ∑ i ∈ Finset.range k,
      (p ^ (i + 1)).totient / orderOf (2 : ZMod (p ^ (i + 1))) := by
  unfold cosets
  rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.sum_map, Finset.sum_filter,
    Finset.sum_range_succ']
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply, pow_zero, lt_irrefl, if_false,
    add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (Nat.one_lt_pow (Nat.succ_ne_zero i) hp.one_lt)]

theorem term_eq (he : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1) (i : ℕ) :
    (p ^ (i + 1)).totient / orderOf (2 : ZMod (p ^ (i + 1))) = primeTerm p := by
  rw [ord_eq_of_e hp hp2 he, Nat.totient_prime_pow hp (by omega : 0 < i + 1), Nat.add_sub_cancel,
    mul_comm (orderOf _), Nat.mul_div_mul_left _ _ (pow_pos hp.pos i)]
  rfl

theorem term_ge (i : ℕ) :
    primeTerm p ≤ (p ^ (i + 1)).totient / orderOf (2 : ZMod (p ^ (i + 1))) := by
  have h1 := Nat.le_of_dvd (Nat.mul_pos (d_pos hp hp2) (pow_pos hp.pos i)) (ord_dvd_upper hp hp2 i)
  calc primeTerm p = (p ^ (i + 1)).totient / (orderOf (2 : ZMod p) * p ^ i) := by
        rw [Nat.totient_prime_pow hp (by omega : 0 < i + 1), Nat.add_sub_cancel,
          mul_comm (orderOf _), Nat.mul_div_mul_left _ _ (pow_pos hp.pos i)]; rfl
    _ ≤ _ := Nat.div_le_div_left h1 (ord_pos hp hp2 i)

theorem primeTerm_pos : 0 < primeTerm p :=
  Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) (d_dvd hp hp2)) (d_pos hp hp2)

theorem term_one_gt (he : 2 ≤ padicValNat p (2 ^ orderOf (2 : ZMod p) - 1)) :
    primeTerm p < (p ^ (1 + 1)).totient / orderOf (2 : ZMod (p ^ (1 + 1))) := by
  have h1 := Nat.le_of_dvd (d_pos hp hp2) (ord_two_dvd hp hp2 he)
  have hq := primeTerm_pos hp hp2
  calc primeTerm p < p * primeTerm p := by
        exact lt_mul_left hq hp.one_lt
    _ = (p ^ (1 + 1)).totient / orderOf (2 : ZMod p) := by
        rw [Nat.totient_prime_pow hp (by norm_num), primeTerm, show 1 + 1 - 1 = 1 by rfl, pow_one,
          Nat.mul_div_assoc _ (d_dvd hp hp2)]
    _ ≤ _ := Nat.div_le_div_left h1 (ord_pos hp hp2 1)

omit hp2 in
/-- Shevelev's identity `a(n) = A006694((p_n - 1)/2)`: the count at `p` is the prime term. -/
theorem k_one : primeTerm p = cosets p := by
  have := cosets_eq hp 1
  rw [pow_one] at this
  rw [this, Finset.sum_range_one, zero_add, pow_one, Nat.totient_prime hp]
  rfl

theorem holds_of_not_wief (hw : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) (k : ℕ) :
    k * primeTerm p = cosets (p ^ k) := by
  have he : padicValNat p (2 ^ orderOf (2 : ZMod p) - 1) = 1 := by
    rw [wief_iff hp hp2] at hw; have := e_pos hp hp2; omega
  rw [cosets_eq hp, Finset.sum_congr rfl fun i _ => term_eq hp hp2 he i]
  simp

theorem fails_of_wief (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) (k : ℕ) (hk : 2 ≤ k) :
    k * primeTerm p < cosets (p ^ k) := by
  rw [wief_iff hp hp2] at hw
  rw [cosets_eq hp]
  have : ∑ _i ∈ Finset.range k, primeTerm p = k * primeTerm p := by simp
  rw [← this]
  exact Finset.sum_lt_sum (fun i _ => term_ge hp hp2 i)
    ⟨1, Finset.mem_range.2 (by omega), term_one_gt hp hp2 hw⟩

theorem characterisation (k : ℕ) (hk : 2 ≤ k) :
    k * primeTerm p ≠ cosets (p ^ k) ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  constructor
  · intro h; by_contra hw; exact h (holds_of_not_wief hp hp2 hw k)
  · intro hw; exact (fails_of_wief hp hp2 hw k hk).ne

end

/-! ## The values at 1093 and 3511 -/

def isP (n : ℕ) : Bool := 2 ≤ n && (List.range 60).all (fun m => m < 2 || n < m * m || n % m != 0)

theorem isP_iff (n : ℕ) (hn : n < 3600) : Nat.Prime n ↔ isP n = true := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    by_cases hm2 : m < 2
    · simp [hm2]
    by_cases hmm : n < m * m
    · simp [hmm]
    have := h m (by omega) (Nat.le_sqrt.2 (by omega))
    right; intro h0; exact this (Nat.dvd_of_mod_eq_zero h0)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms => ?_⟩
    have hmm : m * m ≤ n := Nat.le_sqrt.1 hms
    have hm60 : m < 60 := by nlinarith
    have := h m hm60
    rcases this with (h1 | h1) | h1
    · omega
    · omega
    · intro hd; exact h1 (Nat.mod_eq_zero_of_dvd hd)

theorem count_eq (n : ℕ) (hn : n ≤ 3600) :
    Nat.count Nat.Prime n = Nat.count (fun k => isP k = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro x hx
  exact isP_iff x (by simp at hx; omega)

theorem nth_1093 : Nat.nth Nat.Prime 182 = 1093 := by
  have h : Nat.count Nat.Prime 1093 = 182 := by
    rw [count_eq 1093 (by norm_num)]; decide +kernel
  rw [← h]; exact Nat.nth_count (by norm_num)

theorem nth_3511 : Nat.nth Nat.Prime 489 = 3511 := by
  have h : Nat.count Nat.Prime 3511 = 489 := by
    rw [count_eq 3511 (by norm_num)]; decide +kernel
  rw [← h]; exact Nat.nth_count (by norm_num)

theorem pow_eq_one_iff' (N m : ℕ) : (2 : ZMod N) ^ m = 1 ↔ 2 ^ m % N = 1 % N := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    ZMod.natCast_eq_natCast_iff' (2 ^ m) 1 N

theorem ord_1093 : orderOf (2 : ZMod 1093) = 364 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(pow_eq_one_iff' _ _).2 (by decide +kernel), fun m hm hm0 => ?_⟩
  rw [Ne, pow_eq_one_iff']
  have : ∀ m < 364, 0 < m → 2 ^ m % 1093 ≠ 1 % 1093 := by decide +kernel
  exact this m hm hm0

theorem ord_3511 : orderOf (2 : ZMod 3511) = 1755 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(pow_eq_one_iff' _ _).2 (by decide +kernel), fun m hm hm0 => ?_⟩
  rw [Ne, pow_eq_one_iff']
  have : ∀ m < 1755, 0 < m → 2 ^ m % 3511 ≠ 1 % 3511 := by decide +kernel
  exact this m hm hm0


theorem ord_1093_sq : orderOf (2 : ZMod (1093 ^ 2)) = 364 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(pow_eq_one_iff' _ _).2 (by decide +kernel), fun m hm hm0 => ?_⟩
  rw [Ne, pow_eq_one_iff']
  have : ∀ m < 364, 0 < m → 2 ^ m % 1093 ^ 2 ≠ 1 % 1093 ^ 2 := by decide +kernel
  exact this m hm hm0

theorem ord_3511_sq : orderOf (2 : ZMod (3511 ^ 2)) = 1755 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(pow_eq_one_iff' _ _).2 (by decide +kernel), fun m hm hm0 => ?_⟩
  rw [Ne, pow_eq_one_iff']
  have : ∀ m < 1755, 0 < m → 2 ^ m % 3511 ^ 2 ≠ 1 % 3511 ^ 2 := by decide +kernel
  exact this m hm hm0

theorem cosets_sq (p d : ℕ) (hp : p.Prime) (h1 : orderOf (2 : ZMod p) = d)
    (h2 : orderOf (2 : ZMod (p ^ 2)) = d) : cosets (p ^ 2) = (p - 1) / d + p * (p - 1) / d := by
  rw [cosets_eq hp, Finset.sum_range_succ, Finset.sum_range_one, zero_add, pow_one,
    show (1 + 1 : ℕ) = 2 from rfl, h1, h2, Nat.totient_prime hp,
    Nat.totient_prime_pow hp (by norm_num)]
  simp

theorem part_1093 : Nat.nth Nat.Prime (183 - 1) = 1093 ∧ 1093 ^ 2 ∣ 2 ^ (1093 - 1) - 1 ∧
      orderOf (2 : ZMod (1093 ^ 2)) = 364 ∧ orderOf (2 : ZMod 1093) = 364 ∧
      cosets (1093 ^ 2) = 3282 ∧ 2 * primeTerm 1093 = 6 := by
  have hp : Nat.Prime 1093 := by norm_num
  refine ⟨nth_1093, Nat.dvd_of_mod_eq_zero (by decide +kernel), ord_1093_sq, ord_1093, ?_, ?_⟩
  · rw [cosets_sq 1093 364 hp ord_1093 ord_1093_sq]
  · rw [primeTerm, ord_1093]

theorem part_3511 : Nat.nth Nat.Prime (490 - 1) = 3511 ∧ 3511 ^ 2 ∣ 2 ^ (3511 - 1) - 1 ∧
      orderOf (2 : ZMod (3511 ^ 2)) = 1755 ∧ orderOf (2 : ZMod 3511) = 1755 ∧
      cosets (3511 ^ 2) = 7024 ∧ 2 * primeTerm 3511 = 4 := by
  have hp : Nat.Prime 3511 := by norm_num
  refine ⟨nth_3511, Nat.dvd_of_mod_eq_zero (by decide +kernel), ord_3511_sq, ord_3511, ?_, ?_⟩
  · rw [cosets_sq 3511 1755 hp ord_3511 ord_3511_sq]
  · rw [primeTerm, ord_3511]

end A001917c2Claim

open OMA.S_oeis_a001917_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001917_c2.main :=
  ⟨OMA.A001917Proof.parent_main,
    fun _ hp hp2 k hk => A001917c2Claim.characterisation hp hp2 k hk,
    fun _ hp _ => A001917c2Claim.k_one hp,
    A001917c2Claim.part_1093, A001917c2Claim.part_3511⟩
