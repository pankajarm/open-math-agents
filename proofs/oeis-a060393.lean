import OMAStatements.S_oeis_a060393
import Mathlib

namespace OMA.W217

theorem goodRes (q : ℕ) (hq : q.Prime) : ∃ r : ℕ, ∀ k : ℕ, ¬ q ∣ k ^ 2 + k + r := by
  haveI : Fact q.Prime := ⟨hq⟩
  let f : ZMod q → ZMod q := fun x => x ^ 2 + x
  have hni : ¬ Function.Injective f := by
    intro h
    have h1 : f 0 = f (-1) := by simp [f]
    have h2 := h h1
    have : (1 : ZMod q) = 0 := by
      have := congrArg (fun x => -x) h2
      simpa using this.symm
    exact one_ne_zero this
  have hns : ¬ Function.Surjective f := fun h => hni (Finite.injective_iff_surjective.mpr h)
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨s, hs⟩ := hns
  refine ⟨(-s).val, fun k hk => ?_⟩
  have h0 : ((k ^ 2 + k + (-s).val : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact hk
  push_cast at h0
  rw [ZMod.natCast_val, ZMod.cast_id] at h0
  apply hs (k : ZMod q)
  simp only [f]
  linear_combination h0

theorem adjust (N m F r : ℕ) (hN : N.Prime) (hF : ¬ N ∣ F) :
    ∃ t : ℕ, ((m + t * F : ℕ) : ZMod N) = (r : ZMod N) := by
  haveI : Fact N.Prime := ⟨hN⟩
  have hF0 : (F : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hF
  refine ⟨(((r : ZMod N) - m) * (F : ZMod N)⁻¹).val, ?_⟩
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id, mul_assoc, inv_mul_cancel₀ hF0]
  ring

theorem transfer (q a s F : ℕ) (h : q ∣ F) : q ∣ a + s * F ↔ q ∣ a := by
  exact (Nat.dvd_add_left (Dvd.dvd.mul_left h s))

theorem inv (N : ℕ) : ∃ m : ℕ, ∀ q, q.Prime → q < N → ∀ k, ¬ q ∣ k ^ 2 + k + m := by
  induction N with
  | zero => exact ⟨0, fun q _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨m, hm⟩ := ih
    by_cases hN : N.Prime
    · obtain ⟨r, hr⟩ := goodRes N hN
      have hF : ¬ N ∣ (N - 1).factorial := by
        rw [hN.dvd_factorial]; have := hN.two_le; omega
      obtain ⟨t, ht⟩ := adjust N m (N - 1).factorial r hN hF
      refine ⟨m + t * (N - 1).factorial, fun q hq hqN k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqN with h | h
      · have hd : q ∣ (N - 1).factorial := (hq.dvd_factorial).mpr (by omega)
        have : k ^ 2 + k + (m + t * (N - 1).factorial) = (k ^ 2 + k + m) + t * (N - 1).factorial := by ring
        rw [this, transfer _ _ _ _ hd] at hk
        exact hm q hq h k hk
      · subst h
        apply hr k
        haveI : Fact q.Prime := ⟨hq⟩
        rw [← ZMod.natCast_eq_zero_iff] at hk ⊢
        push_cast at hk ⊢
        rw [← ht]; push_cast; linear_combination hk
    · refine ⟨m, fun q hq hqN k => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqN with h | h
      · exact hm q hq h k
      · subst h; exact absurd hq hN

end OMA.W217

theorem OMA.solution : type_of% @OMA.S_oeis_a060393.main := by
  intro n hn
  intro p
  classical
  have hp : p.Prime := Nat.prime_nth_prime _
  have hex : ∃ m, 2 ≤ m ∧ OMA.S_oeis_a060393.IsSmallestEulerTrinomialPrime m p := by
    obtain ⟨m, hm⟩ := OMA.W217.inv p
    have hF : ¬ p ∣ (p - 1).factorial := by
      rw [hp.dvd_factorial]; have := hp.two_le; omega
    obtain ⟨t, ht⟩ := OMA.W217.adjust p m (p - 1).factorial 0 hp hF
    have hpos : 0 < (p - 1).factorial := Nat.factorial_pos _
    refine ⟨m + (t + p) * (p - 1).factorial, ?_, hp, 0, ?_, ?_⟩
    · have := hp.two_le
      nlinarith
    · have : (0 : ℕ) ^ 2 + 0 + (m + (t + p) * (p - 1).factorial) = (m + t * (p - 1).factorial) + p * (p - 1).factorial := by ring
      rw [this]
      have h2 : p ∣ m + t * (p - 1).factorial := by
        rw [← ZMod.natCast_eq_zero_iff, ht]; simp
      exact Nat.dvd_add h2 (Dvd.intro _ rfl)
    · rintro q hq ⟨j, hj⟩
      by_contra hlt
      push_neg at hlt
      have hd : q ∣ (p - 1).factorial := (hq.dvd_factorial).mpr (by omega)
      have : j ^ 2 + j + (m + (t + p) * (p - 1).factorial) = (j ^ 2 + j + m) + (t + p) * (p - 1).factorial := by ring
      rw [this, OMA.W217.transfer _ _ _ _ hd] at hj
      exact hm q hq hlt j hj
  set m0 := Nat.find hex with hm0
  have hm0s := Nat.find_spec hex
  have hkex : ∃ k, p ∣ k ^ 2 + k + m0 := by
    obtain ⟨k, hk, _⟩ := hm0s.2.2
    exact ⟨k, hk⟩
  refine ⟨Nat.find hkex, ⟨m0, hm0s.1, hm0s.2, fun m' h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩,
    Nat.find_spec hkex, fun j hj => Nat.find_min hkex hj⟩, ?_⟩
  rintro k ⟨m, h2m, hm, hmin, hk, hkmin⟩
  have hmeq : m = m0 := by
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      exact hmin m0 hm0s.1 hlt hm0s.2
    · exact Nat.find_min' hex ⟨h2m, hm⟩
  subst hmeq
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    exact hkmin _ hlt (Nat.find_spec hkex)
  · exact Nat.find_min' hkex hk
