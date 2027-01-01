import OMAStatements.S_oeis_a324249_c2
import Mathlib

namespace KB324249
open OMA.S_oeis_a324249_c2

lemma step_eq {x e y : ℕ} (hy : Odd y) (h : 3 * x + 1 = 2 ^ e * y) : step x = y := by
  have h1 : (2 ^ e * y).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) hy.pos.ne']
    have : y.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hy.not_two_dvd_nat
    simp [this, Nat.Prime.factorization_self Nat.prime_two]
  rw [step, h, h1]
  exact Nat.mul_div_cancel_left _ (by positivity)

lemma step_odd (x : ℕ) : Odd (step x) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)

lemma iter_odd {n : ℕ} (hn : Odd n) (j : ℕ) : Odd (step^[j] n) := by
  cases j with
  | zero => exact hn
  | succ j => rw [Function.iterate_succ_apply']; exact step_odd _

lemma step_up (s c : ℕ) (hc : 0 < c) : step (2 ^ (s + 2) * c - 1) = 2 ^ (s + 1) * (3 * c) - 1 := by
  have h0 : 0 < 2 ^ s * c := by positivity
  apply step_eq (e := 1)
  · refine ⟨2 ^ s * (3 * c) - 1, ?_⟩
    have : 2 ^ (s + 1) * (3 * c) = 2 * (2 ^ s * (3 * c)) := by ring
    have h2 : 2 ^ s * (3 * c) = 3 * (2 ^ s * c) := by ring
    omega
  · have h1 : 2 ^ (s + 2) * c = 4 * (2 ^ s * c) := by ring
    have h2 : 2 ^ (s + 1) * (3 * c) = 6 * (2 ^ s * c) := by ring
    omega

lemma iter_up (K t : ℕ) (ht : 0 < t) : ∀ i, i + 1 ≤ K →
    step^[i] (2 ^ K * t - 1) = 2 ^ (K - i) * (3 ^ i * t) - 1 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨s, hs⟩ : ∃ s, K - i = s + 2 := ⟨K - i - 2, by omega⟩
    rw [hs, step_up s _ (by positivity), show K - (i + 1) = s + 1 by omega, pow_succ 3 i]
    congr 2; ring

lemma iter_ge (K t : ℕ) (ht : 0 < t) (i : ℕ) (hi : i + 1 ≤ K) :
    2 ^ K * t - 1 ≤ step^[i] (2 ^ K * t - 1) := by
  rw [iter_up K t ht i hi]
  apply Nat.sub_le_sub_right
  calc 2 ^ K * t = 2 ^ (K - i) * (2 ^ i * t) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ _ := by gcongr; norm_num

lemma iter_last (K t : ℕ) (hK : 1 ≤ K) (ht : 0 < t) (hd : 4 ^ K ∣ 3 ^ K * t - 1) :
    step^[K] (2 ^ K * t - 1) < t := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Function.iterate_succ_apply', iter_up _ t ht k le_rfl]
  have h3 : 0 < 3 ^ k * t := by positivity
  have h1 : 3 * (2 ^ (k + 1 - k) * (3 ^ k * t) - 1) + 1 = 2 * (3 ^ (k + 1) * t - 1) := by
    have h4 : 3 ^ (k + 1) * t = 3 * (3 ^ k * t) := by ring
    rw [show k + 1 - k = 1 by omega, h4]; omega
  rw [step, h1]
  set z := 2 * (3 ^ (k + 1) * t - 1) with hz
  have h5 : 3 ≤ 3 ^ (k + 1) * t := by
    have h4 : 3 ^ (k + 1) * t = 3 * (3 ^ k * t) := by ring
    omega
  have hz0 : z ≠ 0 := by omega
  have h6 : 2 ^ (2 * (k + 1)) ∣ z := by
    rw [pow_mul]; exact (show (2 : ℕ) ^ 2 = 4 by norm_num) ▸ hd.mul_left 2
  have h7 := (Nat.prime_two.pow_dvd_iff_le_factorization hz0).1 h6
  have h6' : 2 ^ (2 * (k + 1) + 1) ∣ z := by
    rw [pow_succ', pow_mul]; exact mul_dvd_mul_left 2 hd
  have h7' := (Nat.prime_two.pow_dvd_iff_le_factorization hz0).1 h6'
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc z < 2 * (3 ^ (k + 1) * t) := by omega
    _ ≤ 2 * (4 ^ (k + 1) * t) := by gcongr; norm_num
    _ = t * 2 ^ (2 * (k + 1) + 1) := by rw [pow_succ 2, pow_mul]; norm_num; ring
    _ ≤ _ := by gcongr; norm_num

lemma le_self (K t : ℕ) (hK : 1 ≤ K) (_ : 0 < t) : t ≤ 2 ^ K * t - 1 := by
  have : 2 * t ≤ 2 ^ K * t := by
    gcongr
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hK
  omega

lemma drop_eq (K t : ℕ) (hK : 1 ≤ K) (ht : 0 < t) (hd : 4 ^ K ∣ 3 ^ K * t - 1) :
    dropTime (2 ^ K * t - 1) = K := by
  have hmem : K ∈ {j | 1 ≤ j ∧ step^[j] (2 ^ K * t - 1) < 2 ^ K * t - 1} :=
    ⟨hK, (iter_last K t hK ht hd).trans_le (le_self K t hK ht)⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨K, hmem⟩ ?_)
  rintro j ⟨_, h2⟩
  by_contra h
  exact absurd (iter_ge K t ht j (by omega)) (by omega)

lemma slow (K t : ℕ) (hK : 6 ≤ K) (ht : 0 < t) : Slow (2 ^ K * t - 1) := by
  have h1 := le_self K t (by omega) ht
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have h0 : 0 < 2 ^ k * t := by positivity
  have h2 : 2 ^ (k + 2) * t = 4 * (2 ^ k * t) := by ring
  exact ⟨⟨2 * (2 ^ k * t) - 1, by omega⟩, by omega, fun j _ hj => iter_ge _ t ht j (by omega)⟩

/-- index of a slow number -/
lemma index {n : ℕ} (h : Slow n) : ∃ m, 1 ≤ m ∧ start m = n := by
  classical
  exact ⟨Nat.count Slow n + 1, by omega, by simp [start, Nat.nth_count h]⟩

lemma exists_t (K : ℕ) : ∃ t0, ∀ s, 4 ^ K ∣ 3 ^ K * (t0 + 1 + 4 ^ K * s) - 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, by simp⟩
  have hc : Nat.Coprime (3 ^ K) (4 ^ K) := Nat.Coprime.pow _ _ (by norm_num)
  have h1 : 1 < 4 ^ K := Nat.one_lt_pow (by omega) (by norm_num)
  obtain ⟨t, _, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc h1
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at ht
    · exact h
  refine ⟨t - 1, fun s => ?_⟩
  rw [show t - 1 + 1 = t by omega]
  have : (3 ^ K * (t + 4 ^ K * s)) % 4 ^ K = 1 := by
    rw [show 3 ^ K * (t + 4 ^ K * s) = 3 ^ K * t + 4 ^ K * (3 ^ K * s) by ring,
      Nat.add_mul_mod_self_left, ht]
  exact (Nat.modEq_iff_dvd' (by
    have : 0 < 3 ^ K * (t + 4 ^ K * s) := by positivity
    omega)).1 (by rw [Nat.ModEq, this, Nat.mod_eq_of_lt h1])

lemma part1 (K e : ℕ) (hK : 6 ≤ K) (he : e ≤ K) :
    {m | 1 ≤ m ∧ start m % 2 ^ e = 2 ^ e - 1 ∧ a m = K}.Infinite := by
  obtain ⟨t0, ht⟩ := exists_t K
  have hp : ∀ s, 0 < t0 + 1 + 4 ^ K * s := fun s => by omega
  choose f hf1 hf2 using fun s : ℕ => index (slow K _ hK (hp s))
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ (fun s => ⟨hf1 s, ?_, ?_⟩)
  · intro s s' h
    have h1 := hf2 s
    rw [h, hf2 s'] at h1
    have h2 := le_self K _ (by omega) (hp s)
    have h3 := le_self K _ (by omega) (hp s')
    have h4 : 2 ^ K * (t0 + 1 + 4 ^ K * s') = 2 ^ K * (t0 + 1 + 4 ^ K * s) := by omega
    have h5 := Nat.eq_of_mul_eq_mul_left (by positivity) h4
    have h6 : 4 ^ K * s' = 4 ^ K * s := by omega
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h6).symm
  · rw [hf2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
    have hpos : 0 < 2 ^ d * (t0 + 1 + 4 ^ (e + d) * s) := by positivity
    generalize hu : t0 + 1 + 4 ^ (e + d) * s = u at *
    obtain ⟨w, hw⟩ : ∃ w, 2 ^ d * u = w + 1 := ⟨2 ^ d * u - 1, by omega⟩
    have h2 : 0 < 2 ^ e := by positivity
    rw [show 2 ^ (e + d) * u - 1 = (2 ^ e - 1) + 2 ^ e * w by
      rw [pow_add, mul_assoc, hw, mul_add, mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [a, hf2]; exact drop_eq K _ (by omega) (hp s) (ht s)

lemma part3 : (∀ m, 1 ≤ m → 0 < a m) ↔ ∀ n, Odd n → ∃ j, step^[j] n = 1 := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · have : ∃ j, step^[j] n < n := by
          by_cases hs : Slow n
          · obtain ⟨m, hm, hm2⟩ := index hs
            have h2 := h m hm
            rw [a, hm2, dropTime] at h2
            obtain ⟨j, hj⟩ := Nat.nonempty_of_pos_sInf h2
            exact ⟨j, hj.2⟩
          · by_contra hc
            push Not at hc
            exact hs ⟨hn, h1, fun j _ _ => hc j⟩
        obtain ⟨j, hj⟩ := this
        obtain ⟨i, hi⟩ := ih _ hj (iter_odd hn j)
        exact ⟨i + j, by rw [Function.iterate_add_apply, hi]⟩
      · exact ⟨0, by have := hn.pos; simp; omega⟩
  · intro h m hm
    have hinf : (Set.ofPred Slow).Infinite := by
      refine Set.infinite_of_injective_forall_mem (f := fun t : ℕ => 2 ^ 6 * (t + 1) - 1) ?_
        (fun t => slow 6 _ le_rfl (by omega))
      intro x y hxy
      simp only at hxy
      omega
    have hs : Slow (start m) := Nat.nth_mem_of_infinite hinf _
    obtain ⟨j, hj⟩ := h _ hs.1
    have hj0 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · have := hs.2.1; simp at hj; omega
      · exact h0
    have hne : {j | 1 ≤ j ∧ step^[j] (start m) < start m}.Nonempty :=
      ⟨j, hj0, by rw [hj]; exact hs.2.1⟩
    exact (Nat.sInf_mem hne).1

end KB324249

open KB324249 OMA.S_oeis_a324249_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324249_c2.main := by
  refine ⟨part1, fun e => ?_, part3⟩
  obtain ⟨m, h1, h2, h3⟩ := (part1 (e + 6) e (by omega) (by omega)).nonempty
  obtain ⟨m', h1', h2', h3'⟩ := (part1 (e + 7) e (by omega) (by omega)).nonempty
  exact ⟨m, m', h1, h1', by rw [h2, h2'], by omega, by omega, by omega⟩
