import OMAStatements.S_mo_168204_c2
import Mathlib

namespace X3_168204

theorem totProd : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | insert q S hq ih =>
    intro h
    have hqp : q.Prime := h q (Finset.mem_insert_self q S)
    have hS : ∀ p ∈ S, p.Prime := fun p hp => h p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq]
    have hc : Nat.Coprime q (∏ p ∈ S, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      rw [Nat.coprime_primes hqp (hS p hp)]
      rintro rfl
      exact hq hp
    rw [Nat.totient_mul hc, Nat.totient_prime hqp, ih hS]

theorem main1 (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) (a : ℕ) :
    ((Finset.Ico a (a + ∏ p ∈ S, p)).filter (fun n => Nat.Coprime (∏ p ∈ S, p) n)).card =
          ∏ p ∈ S, (p - 1) ∧
      1 ≤ ∏ p ∈ S, (p - 1) ∧ ∃ q, q.Prime ∧ q ∉ S := by
  have hc : ∀ b, ((Finset.Ico b (b + ∏ p ∈ S, p)).filter
      (fun n => Nat.Coprime (∏ p ∈ S, p) n)).card = ∏ p ∈ S, (p - 1) := fun b => by
    rw [Nat.filter_coprime_Ico_eq_totient, totProd S h]
  have hpos : 1 ≤ ∏ p ∈ S, (p - 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have := (h p hp).two_le
    omega
  refine ⟨hc a, hpos, ?_⟩
  have h2 := hc 2
  obtain ⟨x, hx⟩ : ((Finset.Ico 2 (2 + ∏ p ∈ S, p)).filter
      (fun n => Nat.Coprime (∏ p ∈ S, p) n)).Nonempty := by
    rw [← Finset.card_pos, h2]; omega
  rw [Finset.mem_filter, Finset.mem_Ico] at hx
  have hx1 : x ≠ 1 := by omega
  refine ⟨x.minFac, Nat.minFac_prime hx1, fun hm => ?_⟩
  have hd : x.minFac ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hm
  have h1 : x.minFac ∣ Nat.gcd (∏ p ∈ S, p) x := Nat.dvd_gcd hd (Nat.minFac_dvd x)
  rw [hx.2, Nat.dvd_one] at h1
  have := h1
  exact (Nat.minFac_prime hx1).one_lt.ne' this

end X3_168204

theorem OMA.solution : type_of% @OMA.S_mo_168204_c2.main := by
  refine ⟨X3_168204.main1, ?_⟩
  intro hfin
  obtain ⟨q, hq, hqS⟩ := (X3_168204.main1 hfin.toFinset (fun p hp => by simpa using hp) 0).2.2
  exact hqS (by simpa using hq)
