import OMAStatements.S_mo_372973_c2
import Mathlib

namespace W2M372973
open Finset

lemma occ (m : ℕ) (w : Fin m → Bool) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ ((m.factorial) ^ 2 + m) ^ m ∧ OMA.S_mo_372973_c2.Occurs w n := by
  set F := m.factorial with hF
  have hF0 : 0 < F := Nat.factorial_pos m
  set k := F ^ 2 + 1 with hk
  set s := univ.filter (fun i : Fin m => w i = true) with hs
  set n := ∏ i ∈ s, (k + (i : ℕ)) with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => by omega)
  refine ⟨n, hn1, ?_, k, by omega, fun i => ⟨fun hd => ?_, fun hi => ?_⟩⟩
  · have h1 : n ≤ (F ^ 2 + m) ^ s.card :=
      Finset.prod_le_pow_card s _ _ fun i _ => by have := i.isLt; omega
    have h2 : s.card ≤ m := by
      calc s.card ≤ (univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = m := by simp
    exact h1.trans (Nat.pow_le_pow_right (by positivity) h2)
  · by_contra hwi
    have hi := i.isLt
    have hdF : (i : ℕ) + 1 ∣ F := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨c, hc⟩ := hdF
    set B := F * c + 1 with hB
    have hkB : k + (i : ℕ) = ((i : ℕ) + 1) * B := by
      rw [hk, hB, pow_two]; nth_rewrite 1 [hc]; ring
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have hB1 : B ≠ 1 := by rw [hB]; have := Nat.mul_pos hF0 hc0; omega
    set p := B.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime hB1
    have hpB : p ∣ B := Nat.minFac_dvd B
    have hpm : m < p := by
      by_contra hle
      have h1 : p ∣ F := Nat.dvd_factorial hpp.pos (by omega)
      have h2 : p ∣ F * c := Dvd.dvd.mul_right h1 c
      have h3 : p ∣ 1 := (Nat.dvd_add_right h2).1 hpB
      exact hpp.one_lt.ne' (Nat.dvd_one.1 h3)
    have hpn : p ∣ n := (hpB.trans (Dvd.intro_left _ hkB.symm)).trans hd
    obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpn
    have hwj : w j = true := (Finset.mem_filter.1 hj).2
    have hij : (i : ℕ) ≠ (j : ℕ) := by
      intro h; apply hwi; rw [Fin.ext h]; exact hwj
    have hpi : p ∣ k + (i : ℕ) := hpB.trans (Dvd.intro_left _ hkB.symm)
    have hjl := j.isLt
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := Nat.dvd_sub hpj hpi
      have e : k + (j : ℕ) - (k + (i : ℕ)) = (j : ℕ) - i := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    · have := Nat.dvd_sub hpi hpj
      have e : k + (i : ℕ) - (k + (j : ℕ)) = (i : ℕ) - j := by omega
      rw [e] at this
      have := Nat.le_of_dvd (by omega) this
      omega
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

end W2M372973

theorem OMA.solution : type_of% @OMA.S_mo_372973_c2.main := by
  intro m w
  obtain ⟨n, hn1, hnb, ho⟩ := W2M372973.occ m w
  refine ⟨⟨n, hn1, hnb, ho⟩, ?_⟩
  unfold OMA.S_mo_372973_c2.N
  exact (Nat.sInf_le (show n ∈ {n : ℕ | 1 ≤ n ∧ OMA.S_mo_372973_c2.Occurs w n} from
    ⟨hn1, ho⟩)).trans hnb
