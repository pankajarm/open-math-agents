import OMAStatements.S_mo_294647
import Mathlib.Tactic

namespace OMA.W11_294647
open OMA.S_mo_294647

def reflW {n : ℕ} (s : Fin n → Bool) (τ : ℕ) : Fin n → Bool := fun i => if i.val < τ then s i else !s i

lemma stepVal_not (b : Bool) : stepVal (!b) = - stepVal b := by cases b <;> simp [stepVal]

lemma stepVal_le (b : Bool) : stepVal b ≤ 1 := by cases b <;> simp [stepVal]

lemma reflW_le {n : ℕ} (s : Fin n → Bool) (τ t : ℕ) (h : t ≤ τ) :
    walkPos (reflW s τ) t = walkPos s t := by
  unfold walkPos
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < t
  · have : i.val < τ := lt_of_lt_of_le hi h
    simp [reflW, hi, this]
  · simp [hi]

lemma reflW_ge {n : ℕ} (s : Fin n → Bool) (τ t : ℕ) (h : τ ≤ t) :
    walkPos (reflW s τ) t = 2 * walkPos s τ - walkPos s t := by
  unfold walkPos
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < τ
  · have : i.val < t := lt_of_lt_of_le hi h
    simp [reflW, hi, this]; ring
  · by_cases hit : i.val < t
    · simp [reflW, hi, hit, stepVal_not]
    · simp [reflW, hi, hit]

lemma reflW_reflW {n : ℕ} (s : Fin n → Bool) (τ : ℕ) : reflW (reflW s τ) τ = s := by
  funext i; unfold reflW; by_cases hi : i.val < τ <;> simp [hi]

lemma walkPos_zero {n : ℕ} (s : Fin n → Bool) : walkPos s 0 = 0 := by simp [walkPos]

lemma walkPos_succ_le {n : ℕ} (s : Fin n → Bool) (t : ℕ) : walkPos s (t+1) ≤ walkPos s t + 1 := by
  have e : walkPos s (t+1) = walkPos s t + ∑ i : Fin n, (if i.val = t then stepVal (s i) else 0) := by
    unfold walkPos
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : i.val < t
    · have h2 : i.val < t + 1 := by omega
      have h3 : i.val ≠ t := by omega
      simp [h1, h2, h3]
    · by_cases h3 : i.val = t
      · have h2 : i.val < t + 1 := by omega
        simp [h1, h2, h3]
      · have h2 : ¬ i.val < t + 1 := by omega
        simp [h1, h2, h3]
  rw [e]
  have : ∑ i : Fin n, (if i.val = t then stepVal (s i) else 0) ≤ 1 := by
    by_cases ht : t < n
    · rw [Finset.sum_eq_single ⟨t, ht⟩]
      · simp only [if_true]; exact stepVal_le _
      · intro b _ hb
        have : b.val ≠ t := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro i _
        have : i.val ≠ t := by omega
        simp [this]
  linarith

lemma ivt {n : ℕ} (s : Fin n → Bool) (k : ℤ) (hk : 0 < k) :
    ∀ t, t ≤ n → k ≤ walkPos s t → hits s k := by
  intro t
  induction t with
  | zero => intro _ h; rw [walkPos_zero] at h; omega
  | succ t ih =>
    intro ht h
    by_cases h' : k ≤ walkPos s t
    · exact ih (by omega) h'
    · have := walkPos_succ_le s t
      exact ⟨t+1, ht, by omega⟩

open Classical in
noncomputable def tau {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) : ℕ := Nat.find h

lemma tau_spec {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) :
    tau k s h ≤ n ∧ walkPos s (tau k s h) = k := by
  classical
  unfold tau
  exact Nat.find_spec h

lemma tau_min {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) (t : ℕ) (ht : t < tau k s h) :
    ¬ (t ≤ n ∧ walkPos s t = k) := by
  classical
  unfold tau at ht
  exact Nat.find_min h ht

lemma tau_le {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) (t : ℕ) (ht : t ≤ n)
    (hw : walkPos s t = k) : tau k s h ≤ t := by
  by_contra hc
  exact tau_min k s h t (by omega) ⟨ht, hw⟩

lemma hits_reflW {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) :
    hits (reflW s (tau k s h)) k :=
  ⟨tau k s h, (tau_spec k s h).1, by rw [reflW_le _ _ _ le_rfl]; exact (tau_spec k s h).2⟩

lemma tau_reflW {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) (h' : hits (reflW s (tau k s h)) k) :
    tau k (reflW s (tau k s h)) h' = tau k s h := by
  apply le_antisymm
  · apply tau_le
    · exact (tau_spec k s h).1
    · rw [reflW_le _ _ _ le_rfl]; exact (tau_spec k s h).2
  · apply tau_le
    · exact (tau_spec k _ h').1
    · have h1 := tau_spec k _ h'
      have h2 : tau k (reflW s (tau k s h)) h' ≤ tau k s h := by
        apply tau_le
        · exact (tau_spec k s h).1
        · rw [reflW_le _ _ _ le_rfl]; exact (tau_spec k s h).2
      rw [← reflW_le s (tau k s h) _ h2]; exact h1.2

open Classical in
noncomputable def F {n : ℕ} (k : ℤ) (s : Fin n → Bool) : Fin n → Bool :=
  if h : hits s k then reflW s (tau k s h) else s

lemma F_hits {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) : hits (F k s) k := by
  unfold F; rw [dif_pos h]; exact hits_reflW k s h

lemma F_end {n : ℕ} (k : ℤ) (s : Fin n → Bool) (h : hits s k) :
    walkPos (F k s) n = 2 * k - walkPos s n := by
  unfold F; rw [dif_pos h, reflW_ge _ _ _ (tau_spec k s h).1, (tau_spec k s h).2]

lemma F_F {n : ℕ} (k : ℤ) (s : Fin n → Bool) : F k (F k s) = s := by
  by_cases h : hits s k
  · have e : F k s = reflW s (tau k s h) := by unfold F; rw [dif_pos h]
    have h' := hits_reflW k s h
    rw [e]
    unfold F
    rw [dif_pos h', tau_reflW k s h h', reflW_reflW]
  · have e : F k s = s := by unfold F; rw [dif_neg h]
    rw [e, e]

end OMA.W11_294647

open OMA.W11_294647 in
theorem OMA.solution : type_of% @OMA.S_mo_294647.main := by
  intro n k m hk hm
  apply Nat.card_congr
  exact {
    toFun := fun s => ⟨F k s.1, by rw [F_end k s.1 s.2.1, s.2.2]⟩
    invFun := fun s => ⟨F k s.1, by
      have hh : OMA.S_mo_294647.hits s.1 k := ivt s.1 k hk n le_rfl (by rw [s.2]; omega)
      refine ⟨F_hits k s.1 hh, ?_⟩
      rw [F_end k s.1 hh, s.2]; ring⟩
    left_inv := fun s => Subtype.ext (F_F k s.1)
    right_inv := fun s => Subtype.ext (F_F k s.1) }
