import OMAStatements.S_oeis_a001511_c2
import Mathlib

-- Part (i) is the proof on upstream main (PR #247050 by dreadloop), namespaces renamed.

open ArithmeticFunction OMA.S_oeis_a001511_c2 Finset in
theorem OMA.S_oeis_a001511_c2.parent :
    ∀ (n : ℕ), 0 < n → ∀ k : ℕ, oddDivPow n k ∣ evenDivPow n k := by
  intro n hn k
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc := (Nat.coprime_two_left.mpr hm).pow_left e
  have hs : evenDivPow (2 ^ e * m) k + oddDivPow (2 ^ e * m) k = sigma k (2 ^ e) * sigma k m := by
    rw [evenDivPow, oddDivPow, ← sum_add_distrib, ← isMultiplicative_sigma.map_mul_of_coprime hc,
      sigma_apply]
    exact sum_congr rfl fun d _ => by rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp_all
  have ho : oddDivPow (2 ^ e * m) k = sigma k m := by
    rw [oddDivPow, sigma_apply, ← sum_subset (Nat.divisors_subset_of_dvd hn.ne'
      (dvd_mul_left _ _))]
    · exact sum_congr rfl fun d hd => by
        simp [Nat.odd_iff.mp (hm.of_dvd_nat (Nat.mem_divisors.mp hd).1)]
    · intro d hd hd'
      by_cases h : d % 2 = 1
      · exact absurd (((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr h)).pow_right e).dvd_of_dvd_mul_left
          (Nat.mem_divisors.mp hd).1) fun x => hd' (Nat.mem_divisors.mpr ⟨x, hm.pos.ne'⟩)
      · simp_all
  rw [ho] at hs ⊢
  exact (Nat.dvd_add_left dvd_rfl).mp (hs ▸ dvd_mul_left _ _)


namespace OMA.S_oeis_a001511_c2

open Finset


theorem ruler_eq (n : ℕ) (hn : 0 < n) : ruler n = padicValNat 2 n + 1 := by
  rw [ruler, padicValNat.mul (by norm_num) hn.ne', padicValNat_self (p := 2)]
  ring

theorem v_eq {x g : ℕ} (hx : x ≠ 0) (h1 : 2 ^ g ∣ x) (h2 : ¬ 2 ^ (g + 1) ∣ x) : padicValNat 2 x = g := by
  rw [padicValNat_dvd_iff_le hx] at h1 h2
  omega

theorem curling_one_iff (w : List ℕ) (hw : w ≠ []) :
    curling w = 1 ↔ ¬ ∃ x y : List ℕ, y ≠ [] ∧ w = x ++ y ++ y := by
  set S := {k : ℕ | ∃ x y : List ℕ, y ≠ [] ∧ w = x ++ (List.replicate k y).flatten}
  have hbdd : BddAbove S := by
    refine ⟨w.length, fun k ⟨x, y, hy, h⟩ => ?_⟩
    have hl := congrArg List.length h
    simp at hl
    have : 1 ≤ y.length := List.length_pos_iff.mpr hy
    nlinarith
  have h1 : 1 ∈ S := ⟨[], w, hw, by simp⟩
  constructor
  · rintro hc ⟨x, y, hy, h⟩
    have h2 : 2 ∈ S := ⟨x, y, hy, by simp [h]⟩
    have := le_csSup hbdd h2
    change sSup S = 1 at hc
    omega
  · intro hno
    apply le_antisymm
    · refine csSup_le ⟨1, h1⟩ fun k ⟨x, y, hy, h⟩ => ?_
      by_contra hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      apply hno
      refine ⟨x ++ (List.replicate j y).flatten, y, hy, ?_⟩
      rw [h, List.replicate_succ', List.replicate_succ']
      simp
    · exact le_csSup hbdd h1

theorem sq_of (f : ℕ → ℕ) (k : ℕ) (x y : List ℕ) (hy : y ≠ [])
    (h : (List.range k).map f = x ++ y ++ y) :
    ∃ i L, 0 < L ∧ i + 2 * L = k ∧ ∀ j < L, f (i + j) = f (i + L + j) := by
  have hl := congrArg List.length h
  simp at hl
  refine ⟨x.length, y.length, List.length_pos_iff.mpr hy, by omega, fun j hj => ?_⟩
  have e1 := congrArg (fun l => l[x.length + j]?) h
  have e2 := congrArg (fun l => l[x.length + y.length + j]?) h
  simp only [List.getElem?_map, List.getElem?_range (show x.length + j < k by omega),
    List.getElem?_range (show x.length + y.length + j < k by omega)] at e1 e2
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)] at e1
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)] at e2
  rw [show x.length + y.length + j - x.length - y.length = j by omega] at e2
  rw [show x.length + j - x.length = j by omega] at e1
  simpa using e1.trans e2.symm

theorem sq_mk (f : ℕ → ℕ) (i L : ℕ) (h : ∀ j < L, f (i + j) = f (i + L + j)) :
    (List.range (i + 2 * L)).map f =
      (List.range i).map f ++ (List.range L).map (fun j => f (i + j)) ++
        (List.range L).map (fun j => f (i + j)) := by
  rw [show i + 2 * L = i + L + L by ring, List.range_add, List.range_add]
  simp only [List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  simp only [Function.comp, List.mem_range] at hj ⊢
  exact (h j hj).symm

theorem key_sqfree (n L : ℕ) (hn : 0 < n) (hL : 0 < L) (h2 : 2 ^ padicValNat 2 L ∣ n) : padicValNat 2 (n + L) ≠ padicValNat 2 n := by
  set e := padicValNat 2 L
  have hLd : 2 ^ e ∣ L := pow_padicValNat_dvd
  have hLn : ¬ 2 ^ (e + 1) ∣ L := pow_succ_padicValNat_not_dvd hL.ne'
  by_cases hc : 2 ^ (e + 1) ∣ n
  · have h3 : ¬ 2 ^ (e + 1) ∣ n + L := fun h => hLn ((Nat.dvd_add_right hc).mp h)
    rw [padicValNat_dvd_iff_le hn.ne'] at hc
    rw [padicValNat_dvd_iff_le (by omega)] at h3
    omega
  · have hv : padicValNat 2 n = e := v_eq hn.ne' h2 hc
    obtain ⟨u, rfl⟩ := h2
    obtain ⟨w, hw⟩ := hLd
    have hu : ¬ 2 ∣ u := fun h => hc (by rw [pow_succ]; exact Nat.mul_dvd_mul_left _ h)
    have hw2 : ¬ 2 ∣ w := fun h => hLn (by rw [hw, pow_succ]; exact Nat.mul_dvd_mul_left _ h)
    have h3 : 2 ^ (e + 1) ∣ 2 ^ e * u + L := by
      rw [hw, ← mul_add, pow_succ]
      exact Nat.mul_dvd_mul_left _ (by omega)
    rw [padicValNat_dvd_iff_le (by omega)] at h3
    omega

/-- The ruler sequence has no square. -/
theorem sqfree (i L : ℕ) (hL : 0 < L) :
    ¬ ∀ j < L, ruler (i + j + 1) = ruler (i + L + j + 1) := by
  intro h
  set e := padicValNat 2 L
  have hpos : 0 < 2 ^ e := by positivity
  have hle : 2 ^ e ≤ L := Nat.le_of_dvd hL pow_padicValNat_dvd
  set n := 2 ^ e * (i / 2 ^ e + 1)
  have hn1 : i < n := by
    have := Nat.lt_mul_div_succ i hpos
    simpa [n] using this
  have hn2 : n ≤ i + 2 ^ e := by
    have := Nat.mul_div_le i (2 ^ e)
    simp only [n, mul_add, mul_one]
    omega
  have hj := h (n - i - 1) (by omega)
  rw [show i + (n - i - 1) + 1 = n by omega, show i + L + (n - i - 1) + 1 = n + L by omega,
    ruler_eq _ (by omega), ruler_eq _ (by omega)] at hj
  exact key_sqfree n L (by omega) hL (Dvd.intro _ rfl) (by omega)

theorem val_sub (N t g : ℕ) (hN : 2 ^ (g + 1) ∣ N) (ht : 0 < t) (htN : t < N) (hg : padicValNat 2 t = g) :
    padicValNat 2 (N - t) = g := by
  have h1 : 2 ^ g ∣ t := hg ▸ pow_padicValNat_dvd
  have h2 : ¬ 2 ^ (g + 1) ∣ t := hg ▸ pow_succ_padicValNat_not_dvd ht.ne'
  have hgN : 2 ^ g ∣ N := (pow_dvd_pow 2 (Nat.le_succ g)).trans hN
  refine v_eq (by omega) (Nat.dvd_sub hgN h1) fun h => h2 ?_
  have := Nat.dvd_sub hN h
  rwa [Nat.sub_sub_self htN.le] at this

theorem curlingOne_ruler : CurlingOne (fun i => ruler (i + 1)) := by
  refine ⟨fun i => by simp only []; rw [ruler_eq _ (by omega)]; omega, fun k hk => ?_⟩
  rw [curling_one_iff _ (by simp; omega)]
  rintro ⟨x, y, hy, h⟩
  obtain ⟨i, L, hL, -, hsq⟩ := sq_of _ k x y hy h
  exact sqfree i L hL hsq

theorem earliest (b : ℕ → ℕ) (hb : CurlingOne b) (hne : b ≠ (fun i => ruler (i + 1))) :
    ∃ m, (∀ i < m, b i = ruler (i + 1)) ∧ ruler (m + 1) < b m := by
  classical
  have hex : ∃ m, b m ≠ ruler (m + 1) := by
    by_contra h; push Not at h; exact hne (funext h)
  refine ⟨Nat.find hex, fun i hi => not_not.mp (Nat.find_min hex hi), ?_⟩
  set m := Nat.find hex
  have hm : b m ≠ ruler (m + 1) := Nat.find_spec hex
  have agree : ∀ i < m, b i = ruler (i + 1) := fun i hi => not_not.mp (Nat.find_min hex hi)
  by_contra hlt
  have hlt' : b m < ruler (m + 1) := lt_of_le_of_ne (not_lt.mp hlt) hm
  have hb1 : 0 < b m := hb.1 m
  set N := m + 1 with hNdef
  rw [ruler_eq _ (by omega)] at hlt'
  set e := b m - 1 with he
  have hdN : 2 ^ (e + 1) ∣ N := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
  set L := 2 ^ e with hLdef
  have hLpos : 0 < L := by positivity
  have h2L : 2 * L ≤ N := by
    have := Nat.le_of_dvd (by omega) hdN
    rw [pow_succ] at this; omega
  have hLN : 2 ^ e ∣ N := (pow_dvd_pow 2 (Nat.le_succ e)).trans hdN
  have hvNL : padicValNat 2 (N - L) = e := by
    refine v_eq (by omega) (Nat.dvd_sub hLN dvd_rfl) fun h => ?_
    have := Nat.dvd_sub hdN h
    rw [Nat.sub_sub_self (by omega)] at this
    have := Nat.le_of_dvd hLpos this
    rw [pow_succ] at this; omega
  set i := N - 2 * L
  have hsq : ∀ j < L, b (i + j) = b (i + L + j) := by
    intro j hj
    by_cases hjL : j = L - 1
    · subst hjL
      rw [show i + L + (L - 1) = m by omega, agree _ (by omega), ruler_eq _ (by omega),
        show i + (L - 1) + 1 = N - L by omega, hvNL]
      omega
    · set t := L - 1 - j
      have ht : 0 < t := by omega
      have htL : t < L := by omega
      set g := padicValNat 2 t
      have hg : g < e := by
        have : 2 ^ g ≤ t := Nat.le_of_dvd ht pow_padicValNat_dvd
        have h2 : 2 ^ g < 2 ^ e := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
      rw [agree _ (by omega), agree _ (by omega), ruler_eq _ (by omega), ruler_eq _ (by omega),
        show i + j + 1 = (N - L) - t by omega, show i + L + j + 1 = N - t by omega]
      rw [val_sub N t g ((pow_dvd_pow 2 (by omega)).trans hdN) ht (by omega) rfl,
        val_sub (N - L) t g ((pow_dvd_pow 2 (by omega)).trans (Nat.dvd_sub hLN dvd_rfl)) ht
          (by omega) rfl]
  have hpre := sq_mk b i L hsq
  rw [show i + 2 * L = N by omega] at hpre
  have := hb.2 N (by omega)
  rw [curling_one_iff _ (by simp)] at this
  exact this ⟨_, _, by simp; omega, hpre⟩

theorem even_count (n : ℕ) (hn : 0 < n) :
    ((Nat.divisors (2 * n)).filter Even).card = A000005 n := by
  have : (Nat.divisors (2 * n)).filter Even = (Nat.divisors n).image (fun d => 2 * d) := by
    ext x
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx, -⟩, ⟨a, rfl⟩⟩
      refine ⟨a, ⟨?_, hn.ne'⟩, by ring⟩
      rw [← two_mul] at hx
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hx
    · rintro ⟨a, ⟨ha, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 2 ha, by omega⟩, ⟨a, by ring⟩⟩
  rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), A000005]

theorem odd_filter (n : ℕ) (e : ℕ) : (Nat.divisors (2 ^ e * n)).filter Odd = (Nat.divisors n).filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, h0⟩, ho⟩
    refine ⟨⟨?_, fun h => h0 (by simp [h])⟩, ho⟩
    exact ((Nat.coprime_two_right.mpr ho).pow_right e).dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, h0⟩, ho⟩
    exact ⟨⟨Dvd.dvd.mul_left hd _, by positivity⟩, ho⟩

theorem odd_count (n : ℕ) : A001227 (2 * n) = A001227 n := by
  have := odd_filter n 1
  rw [pow_one] at this
  rw [A001227, A001227, this]

theorem formula (n : ℕ) (hn : 0 < n) :
    (ruler n : ℚ) = (A000005 n : ℚ) / (A001227 n : ℚ) := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hc : Nat.Coprime (2 ^ e) m := (Nat.coprime_two_left.mpr hm).pow_left e
  have hr : ruler (2 ^ e * m) = e + 1 := by
    rw [ruler_eq _ hn, padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by simpa [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] using hm)]
  have hd : A000005 (2 ^ e * m) = (e + 1) * (Nat.divisors m).card := by
    rw [A000005, hc.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map,
      Finset.card_range]
  have ho : A001227 (2 ^ e * m) = (Nat.divisors m).card := by
    rw [A001227, odd_filter, Finset.filter_true_of_mem]
    intro d hd
    exact hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
  have hpos : 0 < (Nat.divisors m).card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
  rw [hr, hd, ho]
  push_cast
  field_simp

end OMA.S_oeis_a001511_c2

open OMA.S_oeis_a001511_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001511_c2.main :=
  ⟨parent, fun n hn => ⟨even_count n hn, odd_count n, formula n hn⟩, curlingOne_ruler, earliest⟩
