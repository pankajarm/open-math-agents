import OMAStatements.S_mse_3385196_c2
import Mathlib

namespace K3EProofMse3385196
open OMA.S_mse_3385196_c2

lemma card_X (g : ℕ) : (X g).card = g := by
  unfold X
  rcases Nat.eq_zero_or_pos g with h | hg
  · subst h; simp
  rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
  intro i hi j hj hij
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have hi' : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  simp only at hij
  rw [div_eq_div_iff hi' hj'] at hij
  have : (i : ℚ) = j := by
    have := mul_left_cancel₀ hg' hij
    linarith
  exact_mod_cast this

lemma inter_X (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : X a ∩ X b = X (Nat.gcd a b) := by
  set g := Nat.gcd a b with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨a', ha'⟩ : g ∣ a := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ : g ∣ b := Nat.gcd_dvd_right a b
  have hcop : Nat.Coprime a' b' := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hg
    rw [← hgdef] at this
    have e1 : a / g = a' := by rw [ha']; exact Nat.mul_div_cancel_left a' hg
    have e2 : b / g = b' := by rw [hb']; exact Nat.mul_div_cancel_left b' hg
    rwa [e1, e2] at this
  have ha'0 : 0 < a' := Nat.pos_of_ne_zero (by rintro rfl; simp at ha'; omega)
  have hb'0 : 0 < b' := Nat.pos_of_ne_zero (by rintro rfl; simp at hb'; omega)
  ext q
  simp only [X, Finset.mem_inter, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, ⟨hk1, hka⟩, rfl⟩, ⟨l, ⟨hl1, hlb⟩, hl⟩⟩
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hl' : (l : ℚ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    rw [div_eq_div_iff hl' hk'] at hl
    have hnat : b * k = a * l := by exact_mod_cast hl
    rw [ha', hb'] at hnat
    have hnat' : b' * k = a' * l := by
      have := hnat; rw [mul_assoc, mul_assoc] at this
      exact Nat.eq_of_mul_eq_mul_left hg this
    have hdvd : a' ∣ k := by
      have : a' ∣ b' * k := ⟨l, hnat'⟩
      exact hcop.dvd_of_dvd_mul_left this
    obtain ⟨j, rfl⟩ := hdvd
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h] at hk1
      · exact h
    have hjg : j ≤ g := by
      rw [ha'] at hka
      exact Nat.le_of_mul_le_mul_left (by linarith) ha'0
    refine ⟨j, ⟨hj1, hjg⟩, ?_⟩
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have ha'q : (a' : ℚ) ≠ 0 := by exact_mod_cast ha'0.ne'
    rw [ha']; push_cast
    field_simp
  · rintro ⟨j, ⟨hj1, hjg⟩, rfl⟩
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have ha'q : (a' : ℚ) ≠ 0 := by exact_mod_cast ha'0.ne'
    have hb'q : (b' : ℚ) ≠ 0 := by exact_mod_cast hb'0.ne'
    refine ⟨⟨a' * j, ⟨?_, ?_⟩, ?_⟩, ⟨b' * j, ⟨?_, ?_⟩, ?_⟩⟩
    · nlinarith
    · rw [ha', mul_comm g a']; exact Nat.mul_le_mul_left a' hjg
    · rw [ha']; push_cast; field_simp
    · nlinarith
    · rw [hb', mul_comm g b']; exact Nat.mul_le_mul_left b' hjg
    · rw [hb']; push_cast; field_simp

lemma rad_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ≤ rad n := by
  unfold rad
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · exact Nat.primeFactors_mono h hn
  · intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma reduce (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (c : ℕ) (hc : 0 < c)
    (h1 : stmt1 1 (a + b - 1)) :
    a + b < 2 * rad (c * (a + b) * (a + b - 1)) ^ 2 := by
  unfold stmt1 at h1
  have e : 1 + (a + b - 1) = a + b := by omega
  rw [e] at h1
  have hd : 1 * (a + b - 1) * (a + b) ∣ c * (a + b) * (a + b - 1) :=
    ⟨c, by ring⟩
  have hn : c * (a + b) * (a + b - 1) ≠ 0 := by
    have : 0 < a + b - 1 := by omega
    positivity
  have := rad_le_of_dvd hd hn
  calc a + b < 2 * rad (1 * (a + b - 1) * (a + b)) ^ 2 := h1
    _ ≤ 2 * rad (c * (a + b) * (a + b - 1)) ^ 2 := by gcongr

end K3EProofMse3385196

open K3EProofMse3385196 OMA.S_mse_3385196_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_3385196_c2.main := by
  refine ⟨fun a b ha hb => ?_, fun a b ha hb _ h1 => ?_⟩
  · rw [inter_X a b ha hb, card_X]; exact ⟨rfl, rfl⟩
  · refine ⟨fun _ => reduce a b ha hb _ ?_ h1, fun _ => reduce a b ha hb _ ?_ h1⟩
    · exact lt_max_of_lt_left ha
    · exact lt_min ha hb
