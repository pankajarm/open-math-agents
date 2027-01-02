import OMAStatements.S_mo_347257_c2
import Mathlib

namespace W2

open OMA.S_mo_347257_c2

lemma freq_eq {r t : ℕ} (w : Fin t → Fin r) (i : Fin r) :
    frequency w i = (Finset.univ.filter (fun j => i = w j)).card := by
  simp [frequency, Finset.sum_boole]

lemma sum_freq {r t : ℕ} (w : Fin t → Fin r) : ∑ i, frequency w i = t := by
  unfold frequency
  rw [Finset.sum_comm]
  simp

lemma lower {r k m t : ℕ} (w : Fin t → Fin r) (h : reached k m (frequency w)) : k * m ≤ t := by
  set A := Finset.univ.filter (fun i => m ≤ frequency w i)
  have h1 : A.card • m ≤ ∑ i ∈ A, frequency w i :=
    Finset.card_nsmul_le_sum A _ m (fun i hi => (Finset.mem_filter.mp hi).2)
  have h2 : ∑ i ∈ A, frequency w i ≤ ∑ i, frequency w i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_freq] at h2
  simp only [smul_eq_mul] at h1
  exact le_trans (Nat.mul_le_mul_right m h) (h1.trans h2)

lemma card_pi {r t : ℕ} (i : Fin r) (S : Finset (Fin t)) :
    (Fintype.piFinset (fun j => if j ∈ S then ({i} : Finset (Fin r)) else Finset.univ)).card
      = r ^ (t - S.card) := by
  rw [Fintype.card_piFinset]
  have : ∀ j : Fin t, ((if j ∈ S then ({i} : Finset (Fin r)) else Finset.univ)).card
      = if j ∈ S then 1 else r := by
    intro j; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff]
  simp

lemma upper {r k m t : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.filter (fun word : Fin t → Fin r => reached k m (frequency word))).card
      ≤ r * (t.choose m * r ^ (t - m)) := by
  classical
  have hsub : Finset.univ.filter (fun word : Fin t → Fin r => reached k m (frequency word)) ⊆
      Finset.univ.biUnion (fun i : Fin r => (Finset.univ.powersetCard m).biUnion
        (fun S => Fintype.piFinset
          (fun j => if j ∈ S then ({i} : Finset (Fin r)) else Finset.univ))) := by
    intro w hw
    have hr : reached k m (frequency w) := (Finset.mem_filter.mp hw).2
    obtain ⟨i, hi⟩ : (Finset.univ.filter (fun i => m ≤ frequency w i)).Nonempty := by
      rw [← Finset.card_pos]; omega
    have hi' : m ≤ (Finset.univ.filter (fun j => i = w j)).card := by
      rw [← freq_eq]; exact (Finset.mem_filter.mp hi).2
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hi'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ, Fintype.mem_piFinset]
    refine ⟨i, S, hSc, fun j => ?_⟩
    split_ifs with hj
    · have := (Finset.mem_filter.mp (hS hj)).2
      simp [this]
    · simp
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  have hb : ∀ i : Fin r, ((Finset.univ.powersetCard m).biUnion
        (fun S : Finset (Fin t) => Fintype.piFinset
          (fun j : Fin t => if j ∈ S then ({i} : Finset (Fin r)) else Finset.univ))).card
        ≤ t.choose m * r ^ (t - m) := by
    intro i
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun S hS => by
      rw [card_pi, (Finset.mem_powersetCard.mp hS).2])]
    simp
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans (le_of_eq ?_)
  simp

end W2

theorem OMA.solution : type_of% @OMA.S_mo_347257_c2.main := by
  intro r k m t hr hk hm
  refine ⟨fun ht => ?_, ?_⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ h
    have := W2.lower w h
    omega
  · have hu := W2.upper (r := r) (m := m) (t := t) hk
    have hrq : (0 : ℚ) < r := by exact_mod_cast hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases lt_or_ge t m with htm | htm
    · have h0 : (Finset.univ.filter (fun word : Fin t → Fin r =>
          OMA.S_mo_347257_c2.reached k m (OMA.S_mo_347257_c2.frequency word))).card = 0 := by
        have h1 := hu
        rw [Nat.choose_eq_zero_of_lt htm] at h1
        simpa using h1
      rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · have hc : ((t.choose m : ℕ) : ℚ) * (m.factorial : ℚ) ≤ (t : ℚ) ^ m := by
        have h2 := Nat.descFactorial_le_pow t m
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h2
        exact_mod_cast h2
      have hu' : ((Finset.univ.filter (fun word : Fin t → Fin r =>
          OMA.S_mo_347257_c2.reached k m (OMA.S_mo_347257_c2.frequency word))).card : ℚ)
          ≤ r * ((t.choose m : ℚ) * (r : ℚ) ^ (t - m)) := by exact_mod_cast hu
      have hpow : (r : ℚ) * (r : ℚ) ^ (t - m) * (r : ℚ) ^ (m - 1) = (r : ℚ) ^ t := by
        have e : t = (t - m) + 1 + (m - 1) := by omega
        conv_rhs => rw [e]
        ring
      calc _ ≤ r * ((t.choose m : ℚ) * (r : ℚ) ^ (t - m)) * ((m.factorial : ℚ) * (r : ℚ) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_right hu' (by positivity)
        _ = ((t.choose m : ℚ) * (m.factorial : ℚ)) * ((r : ℚ) * (r : ℚ) ^ (t - m) * (r : ℚ) ^ (m - 1)) := by ring
        _ ≤ (t : ℚ) ^ m * (r : ℚ) ^ t := by
            rw [hpow]; exact mul_le_mul_of_nonneg_right hc (by positivity)
