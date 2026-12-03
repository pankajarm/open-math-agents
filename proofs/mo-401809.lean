import OMAStatements.S_mo_401809
import Mathlib

namespace OMA.W208b

open OMA.S_mo_401809

lemma part1 (S : Set ℕ) : (∃ f, ProtoPrime S f) ↔ ∀ B : ℕ, ∃ s ∈ S, 1 < s ∧ B < s.minFac := by
  constructor
  · rintro ⟨f, hmono, hS, hcop⟩ B
    by_contra hcon
    push Not at hcon
    have hmap : ∀ i ∈ Finset.Icc 2 (B + 3), (f i).minFac ∈ Finset.range (B + 1) := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have : i ≤ f i := hmono.id_le i
      have := hcon (f i) (hS i) (by omega)
      simp only [Finset.mem_range]
      omega
    obtain ⟨i, hi, j, hj, hij, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hmap
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hfi : f i ≠ 1 := by have : i ≤ f i := hmono.id_le i; omega
    have hp := Nat.minFac_prime hfi
    have h1 : (f i).minFac ∣ f i := Nat.minFac_dvd _
    have h2 : (f i).minFac ∣ f j := heq ▸ Nat.minFac_dvd _
    have h3 := Nat.dvd_gcd h1 h2
    rw [(hcop hij).gcd_eq_one] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  · intro h
    choose g hgS hg using h
    let f : ℕ → ℕ := fun n => Nat.rec (g 0) (fun _ x => g x) n
    have hf0 : f 0 = g 0 := rfl
    have hfs : ∀ n, f (n + 1) = g (f n) := fun n => rfl
    have hpos : ∀ n, 1 < f n := by
      intro n
      cases n with
      | zero => exact (hg 0).1
      | succ n => rw [hfs]; exact (hg _).1
    have hlt : ∀ n, f n < (f (n + 1)).minFac := by
      intro n; rw [hfs]; exact (hg _).2
    have hstep : ∀ n, f n < f (n + 1) := by
      intro n
      have := Nat.minFac_le (show 0 < f (n + 1) by have := hpos (n + 1); omega)
      have := hlt n
      omega
    have hmono : StrictMono f := strictMono_nat_of_lt_succ hstep
    have key : ∀ i j, i < j → Nat.Coprime (f j) (f i) := by
      intro i j hij
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have h1 : f i ≤ f k := hmono.monotone (by omega)
      exact Nat.coprime_of_lt_minFac (by have := hpos i; omega) (lt_of_le_of_lt h1 (hlt k))
    refine ⟨f, hmono, ?_, ?_⟩
    · intro n
      cases n with
      | zero => exact hgS 0
      | succ n => rw [hfs]; exact hgS _
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact (key i j h).symm
      · exact key j i h

lemma part2 : ProtoPrime squaresAndSuccessors primeSquare := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have := Nat.nth_strictMono Nat.infinite_setOfPred_prime hij
    exact Nat.pow_lt_pow_left this (by norm_num)
  · intro i
    exact ⟨Nat.nth Nat.Prime i, Or.inl rfl⟩
  · intro i j hij
    have hne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime j :=
      fun h => hij ((Nat.nth_injective Nat.infinite_setOfPred_prime) h)
    exact Nat.Coprime.pow 2 2
      ((Nat.coprime_primes (Nat.prime_nth_prime i) (Nat.prime_nth_prime j)).2 hne)

lemma part3 (p : ℕ) (hp : p.Prime) : p ∈ squaresAndSuccessors ↔ ∃ n : ℕ, p = n ^ 2 + 1 := by
  constructor
  · rintro ⟨n, h | h⟩
    · exact absurd (h ▸ hp) (Nat.Prime.not_prime_pow (le_refl 2))
    · exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, Or.inr h⟩

lemma part4 (X : ℕ) : countUpTo (Set.range primeSquare) X = X.sqrt.primeCounting := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  unfold countUpTo
  rw [← Finset.card_image_of_injective (Nat.primesLE X.sqrt)
    (Nat.pow_left_injective (n := 2) (by norm_num))]
  congr 1
  · ext m
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range, Finset.mem_image,
      Nat.mem_primesLE, primeSquare, Nat.le_sqrt']
    constructor
    · rintro ⟨hm, i, rfl⟩
      exact ⟨Nat.nth Nat.Prime i, ⟨by omega, Nat.prime_nth_prime i⟩, rfl⟩
    · rintro ⟨p, ⟨hpX, hp⟩, rfl⟩
      exact ⟨by omega, Nat.count Nat.Prime p, by rw [Nat.nth_count hp]⟩

lemma aux_log : ∀ᶠ s : ℝ in Filter.atTop, 2 * Real.log (s + 2) ≤ (s - 2) * Real.log 2 := by
  have h1 := (Real.isLittleO_log_id_atTop.bound (c := Real.log 2 / 8) (by positivity))
  have h2 : Filter.Tendsto (fun s : ℝ => s + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id
  filter_upwards [h2.eventually h1, Filter.eventually_ge_atTop (4 : ℝ)] with s hs hs4
  have hl : 0 ≤ Real.log (s + 2) := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (show (0:ℝ) ≤ s + 2 by linarith)] at hs
  nlinarith

lemma part5 : ∀ᶠ X : ℕ in Filter.atTop,
      Real.log 2 * (Real.sqrt X / Real.log X) ≤ (countUpTo (Set.range primeSquare) X : ℝ) ∧
      (countUpTo (Set.range primeSquare) X : ℝ) ≤
        (2 * (Real.log 4 + 1)) * (Real.sqrt X / Real.log X) := by
  have hT : Filter.Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have E := (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos).and
    (aux_log.and (Filter.eventually_ge_atTop (4 : ℝ)))
  filter_upwards [hT.eventually E] with X hX
  obtain ⟨hup, hlog, hs4⟩ := hX
  set s := Real.sqrt (X : ℝ) with hs
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hlogX : Real.log X = 2 * Real.log s := by
    rw [hs, Real.log_sqrt hX0]; ring
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hfl : ⌊s⌋₊ = X.sqrt := Real.nat_floor_real_sqrt_eq_nat_sqrt
  rw [part4, ← hfl, hlogX]
  have hge := Chebyshev.pi_ge' (x := s) (by linarith)
  constructor
  · refine le_trans ?_ hge
    rw [show Real.log 2 * (s / (2 * Real.log s)) = (Real.log 2 * s / 2) / Real.log s by
      field_simp]
    rw [div_le_div_iff_of_pos_right hls]
    nlinarith
  · refine le_trans hup (le_of_eq ?_)
    field_simp

end OMA.W208b

theorem OMA.solution : type_of% @OMA.S_mo_401809.main :=
  ⟨OMA.W208b.part1, OMA.W208b.part2, OMA.W208b.part3, OMA.W208b.part4, OMA.W208b.part5⟩
