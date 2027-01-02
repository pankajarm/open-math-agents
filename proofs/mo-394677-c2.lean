import OMAStatements.S_mo_394677_c2
import Mathlib

namespace OMA.P_mo_394677_c2

open Polynomial
open OMA.S_mo_394677_c2

lemma size_elt (μ : ℕ → ℝ) (s) : size (elt μ s) = (s.map fun k => 1 + μ k).prod := by
  unfold size elt
  rw [eval_multiset_prod, Multiset.map_map]
  simp

lemma elt_inj {μ : ℕ → ℝ} (h : Function.Injective μ) : Function.Injective (elt μ) := by
  intro s t hst
  have r : ∀ s, (elt μ s).roots = s.map fun k => -μ k := by
    intro s
    have := roots_multiset_prod_X_sub_C (s.map fun k => -μ k)
    rw [Multiset.map_map] at this
    simpa [elt, Function.comp_def, sub_neg_eq_add] using this
  have h1 := congrArg roots hst
  rw [r, r] at h1
  exact Multiset.map_injective (fun a b hab => h (neg_injective hab)) h1

lemma adm_ge {μ : ℕ → ℝ} (h : Admissible μ) (k : ℕ) : 2 ≤ 1 + μ k := by
  have := h.2.1.monotone (Nat.zero_le k)
  linarith [h.1]

lemma one_le_size {μ : ℕ → ℝ} (h : Admissible μ) (s) : 1 ≤ size (elt μ s) := by
  rw [size_elt]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    nlinarith [adm_ge h a]

lemma card_le {μ : ℕ → ℝ} (h : Admissible μ) (s) :
    (2 : ℝ) ^ Multiset.card s ≤ size (elt μ s) := by
  rw [size_elt]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_le_mul (adm_ge h a) ih (by positivity) (by linarith [adm_ge h a])

lemma mem_le {μ : ℕ → ℝ} (h : Admissible μ) {s : Multiset ℕ} {k} (hk : k ∈ s) :
    μ k ≤ size (elt μ s) := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hk
  have := one_le_size h t
  rw [size_elt] at *
  rw [Multiset.map_cons, Multiset.prod_cons]
  nlinarith [adm_ge h k]

lemma fin_le {μ : ℕ → ℝ} (h : Admissible μ) (B : ℝ) : {s | size (elt μ s) ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2.2.eventually_gt_atTop B)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
  refine (Set.finite_Iic (M • Multiset.range N)).subset fun s hs => ?_
  have hs : size (elt μ s) ≤ B := hs
  rw [Set.mem_Iic, Multiset.le_iff_count]
  intro k
  rw [Multiset.count_nsmul]
  by_cases hk : k ∈ s
  · have h1 : k < N := by
      by_contra hc
      have := hN k (not_lt.1 hc)
      linarith [mem_le h hk]
    have h2 : Multiset.card s ≤ M := by
      by_contra hc
      have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (not_le.1 hc).le
      linarith [card_le h s]
    have h3 : Multiset.count k (Multiset.range N) = 1 :=
      Multiset.count_eq_one_of_mem (Multiset.nodup_range N) (Multiset.mem_range.2 h1)
    rw [h3, mul_one]
    exact (Multiset.count_le_card k s).trans h2
  · rw [Multiset.count_eq_zero_of_notMem hk]; exact Nat.zero_le _

lemma elt_zero (μ : ℕ → ℝ) : elt μ 0 = 1 := by simp [elt]

lemma enum {μ : ℕ → ℝ} (h : Admissible μ) (hi : Function.Injective fun s => size (elt μ s)) :
    ∃ g, Enumerates μ g := by
  classical
  let f : Multiset ℕ → ℝ := fun s => size (elt μ s)
  -- the rank of an element
  let c : Multiset ℕ → ℕ := fun s => {t | f t < f s}.ncard
  have hf : ∀ s, {t | f t < f s}.Finite := fun s => (fin_le h (f s)).subset fun t ht => (show f t < f s from ht).le
  have c1 : ∀ s t, f s < f t → c s < c t := fun s t hst =>
    Set.ncard_lt_ncard ⟨fun u hu => lt_trans hu hst, fun hc => lt_irrefl (f s) (hc hst)⟩ (hf t)
  have ci : Function.Injective c := by
    intro s t hst
    rcases lt_trichotomy (f s) (f t) with h1 | h1 | h1
    · exact absurd hst (c1 _ _ h1).ne
    · exact hi h1
    · exact absurd hst (c1 _ _ h1).ne'
  have down : ∀ n s, n < c s → ∃ t, c t = n := by
    intro n s hn
    have e : c '' {t | f t < f s} ⊆ Set.Iio (c s) := by
      rintro _ ⟨t, ht, rfl⟩; exact c1 _ _ ht
    have e2 : c '' {t | f t < f s} = Set.Iio (c s) := by
      refine Set.eq_of_subset_of_ncard_le e ?_ (Set.finite_Iio _)
      rw [Set.ncard_image_of_injective _ ci, Set.ncard_eq_toFinset_card', Set.toFinset_Iio,
        Nat.card_Iio]
    have : n ∈ c '' {t | f t < f s} := by rw [e2]; exact hn
    obtain ⟨t, _, ht⟩ := this
    exact ⟨t, ht⟩
  have cs : Function.Surjective c := by
    intro n
    by_contra hc
    have hb : ∀ s, c s < n := by
      intro s
      by_contra h1
      rcases (not_lt.1 h1).lt_or_eq with h2 | h2
      · exact hc (down n s h2)
      · exact hc ⟨s, h2.symm⟩
    exact Set.infinite_univ ((Set.finite_Iio n).of_injOn (f := c) (fun s _ => hb s) ci.injOn)
  let e := Equiv.ofBijective c ⟨ci, cs⟩
  have he : ∀ n, c (e.symm n) = n := fun n => e.apply_symm_apply n
  refine ⟨fun n => elt μ (e.symm n), ?_, ?_, ?_⟩
  · have : c 0 = 0 := by
      have : {t | f t < f 0} = ∅ := by
        ext t
        have := one_le_size h t
        simp only [f, elt_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        simpa [size] using this
      change {t | f t < f 0}.ncard = 0
      rw [this, Set.ncard_empty]
    have : e.symm 0 = 0 := ci (by rw [he, this])
    change elt μ (e.symm 0) = 1
    rw [this, elt_zero]
  · intro m n hmn
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with h1 | h1
    · have := c1 _ _ h1
      rw [he, he] at this
      omega
    · have h2 : e.symm n = e.symm m := hi h1
      exact hmn.ne' (e.symm.injective h2)
  · ext x
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨e s, by simp⟩

lemma nth_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k

lemma adm_odd : Admissible oddPrimeShift := by
  have sm : StrictMono fun k => Nat.nth Nat.Prime (k + 1) := fun a b hab =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have sm' : StrictMono oddPrimeShift := fun a b hab => by
    have h1 : Nat.nth Nat.Prime (a + 1) < Nat.nth Nat.Prime (b + 1) := sm hab
    have h2 : (Nat.nth Nat.Prime (a + 1) : ℝ) < Nat.nth Nat.Prime (b + 1) := by exact_mod_cast h1
    unfold oddPrimeShift
    linarith
  refine ⟨?_, sm', ?_⟩
  · unfold oddPrimeShift
    rw [zero_add, Nat.nth_prime_one_eq_three]
    norm_num
  · unfold oddPrimeShift
    exact Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp sm.tendsto_atTop)

lemma size_odd (s : Multiset ℕ) : size (elt oddPrimeShift s) =
    ((s.map fun k => Nat.nth Nat.Prime (k + 1)).prod : ℕ) := by
  rw [size_elt, Nat.cast_multiset_prod, Multiset.map_map]
  simp [oddPrimeShift]

lemma odd_inj : Function.Injective fun s => size (elt oddPrimeShift s) := by
  intro s t hst
  have hst : size (elt oddPrimeShift s) = size (elt oddPrimeShift t) := hst
  rw [size_odd, size_odd, Nat.cast_inj] at hst
  have h1 := congrArg UniqueFactorizationMonoid.normalizedFactors hst
  have hp : ∀ s : Multiset ℕ, ∀ p ∈ s.map fun k => Nat.nth Nat.Prime (k + 1), Prime p := by
    intro s p hp
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.1 hp
    exact (nth_prime _).prime
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (hp s),
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (hp t)] at h1
  refine Multiset.map_injective (fun a b hab => ?_) h1
  have := Nat.nth_injective Nat.infinite_setOfPred_prime hab
  omega

lemma odd_ex (n : ℕ) : ∃ s, size (elt oddPrimeShift s) = 2 * n + 1 ∧
    Multiset.card s = ArithmeticFunction.cardFactors (2 * n + 1) := by
  let L : Multiset ℕ := ((2 * n + 1).primeFactorsList : Multiset ℕ)
  have hL : ∀ p ∈ L, Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1 + 1) = p := by
    intro p hp
    have hp : p ∈ (2 * n + 1).primeFactorsList := hp
    have pp := Nat.prime_of_mem_primeFactorsList hp
    have h2 : p ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactorsList hp
      omega
    have h3 : 2 < p := lt_of_le_of_ne pp.two_le h2.symm
    have : 0 < Nat.count Nat.Prime p := by
      have := Nat.count_strict_mono Nat.prime_two h3
      omega
    rw [Nat.sub_add_cancel this, Nat.nth_count pp]
  refine ⟨L.map fun p => Nat.count Nat.Prime p - 1, ?_, ?_⟩
  · rw [size_odd, Multiset.map_map]
    have : L.map ((fun k => Nat.nth Nat.Prime (k + 1)) ∘ fun p => Nat.count Nat.Prime p - 1) = L := by
      conv_rhs => rw [← Multiset.map_id L]
      exact Multiset.map_congr rfl hL
    rw [this, Multiset.prod_coe, Nat.prod_primeFactorsList (by omega)]
    push_cast
    ring
  · rw [Multiset.card_map, ArithmeticFunction.cardFactors_apply]
    rfl

theorem result :
    (∀ μ : ℕ → ℝ, Admissible μ → Function.Injective (elt μ)) ∧
    (∀ μ : ℕ → ℝ, Admissible μ →
      ((∃ g, Enumerates μ g) ↔ ∀ s t, size (elt μ s) = size (elt μ t) → s = t)) ∧
    (∃ μ : ℕ → ℝ, Admissible μ ∧ ¬ ∃ g, Enumerates μ g) ∧
    (Admissible oddPrimeShift ∧ ∃ g, Enumerates oddPrimeShift g ∧
      ∀ n : ℕ, size (g n) = 2 * n + 1 ∧
        ∀ s, elt oddPrimeShift s = g n →
          Multiset.card s = ArithmeticFunction.cardFactors (2 * n + 1)) := by
  have iff : ∀ μ : ℕ → ℝ, Admissible μ →
      ((∃ g, Enumerates μ g) ↔ ∀ s t, size (elt μ s) = size (elt μ t) → s = t) := by
    intro μ h
    constructor
    · rintro ⟨g, _, g1, g2⟩ s t hst
      obtain ⟨m, hm⟩ : elt μ s ∈ Set.range g := by rw [g2]; exact ⟨s, rfl⟩
      obtain ⟨n, hn⟩ : elt μ t ∈ Set.range g := by rw [g2]; exact ⟨t, rfl⟩
      rw [← hm, ← hn] at hst
      have : m = n := g1.injective hst
      subst this
      exact elt_inj h.2.1.injective (hm.symm.trans hn)
    · exact fun hi => enum h fun s t hst => hi s t hst
  refine ⟨fun μ h => elt_inj h.2.1.injective, iff, ?_, adm_odd, ?_⟩
  · have ha : Admissible fun k : ℕ => (k : ℝ) + 2 := by
      refine ⟨by norm_num, fun a b hab => ?_, ?_⟩
      · have : (a : ℝ) < b := by exact_mod_cast hab
        change (a : ℝ) + 2 < b + 2
        linarith
      · exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine ⟨_, ha, fun hg => ?_⟩
    have := (iff _ ha).1 hg {0, 0} {6} (by rw [size_elt, size_elt]; norm_num)
    exact absurd (congrArg Multiset.card this) (by decide)
  · choose f hf hc using odd_ex
    refine ⟨fun n => elt oddPrimeShift (f n), ⟨?_, ?_, ?_⟩, fun n => ⟨hf n, fun s hs => ?_⟩⟩
    · have : f 0 = 0 := by
        have := hc 0
        simpa using this
      change elt _ (f 0) = 1
      rw [this, elt_zero]
    · intro m n hmn
      have : (m : ℝ) < n := by exact_mod_cast hmn
      change size _ < size _
      rw [hf, hf]
      linarith
    · ext x
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨s, rfl⟩
        have hodd : Odd (s.map fun k => Nat.nth Nat.Prime (k + 1)).prod := by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            rw [Multiset.map_cons, Multiset.prod_cons]
            refine Odd.mul ((nth_prime _).odd_of_ne_two fun h => ?_) ih
            rw [← Nat.nth_prime_zero_eq_two] at h
            have := Nat.nth_injective Nat.infinite_setOfPred_prime h
            omega
        obtain ⟨n, hn⟩ := hodd
        refine ⟨n, congrArg _ (odd_inj ?_)⟩
        change size _ = size _
        rw [hf, size_odd, hn]
        push_cast
        ring
    · rw [elt_inj adm_odd.2.1.injective hs, hc]

end OMA.P_mo_394677_c2

theorem OMA.solution : type_of% @OMA.S_mo_394677_c2.main := @OMA.P_mo_394677_c2.result
