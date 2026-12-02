import OMAStatements.S_mo_396643
import Mathlib

namespace OMA.W223b
open OMA.S_mo_396643

theorem gle (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (0:ℝ) < Nat.gcd a b ∧ (Nat.gcd a b : ℝ) ≤ a ∧ (Nat.gcd a b : ℝ) ≤ b := by
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  · exact_mod_cast Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  · exact_mod_cast Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)

theorem k1aa (a : ℕ) (ha : 0 < a) : k1 a a = 1 := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  unfold k1
  rw [Nat.gcd_self]
  field_simp
  ring

theorem k2aa (a : ℕ) (ha : 0 < a) : k2 a a = 1 := by
  have h : (0:ℝ) < a := by exact_mod_cast ha
  unfold k2
  rw [Nat.gcd_self]
  field_simp

theorem k1le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k1 a b ≤ 1 := by
  obtain ⟨hg, h1, h2⟩ := gle a b ha hb
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  unfold k1
  rw [div_le_one (by linarith)]
  linarith

theorem k2le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : k2 a b ≤ 1 := by
  obtain ⟨hg, h1, h2⟩ := gle a b ha hb
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  unfold k2
  rw [div_le_one (by positivity)]
  nlinarith

theorem k1eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (he : k1 a b = 1) : a = b := by
  obtain ⟨hg, h1, h2⟩ := gle a b ha hb
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  unfold k1 at he
  rw [div_eq_one_iff_eq (by linarith)] at he
  have : (a:ℝ) = b := by linarith
  exact_mod_cast this

theorem k2eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (he : k2 a b = 1) : a = b := by
  obtain ⟨hg, h1, h2⟩ := gle a b ha hb
  have h : (0:ℝ) < a := by exact_mod_cast ha
  have h' : (0:ℝ) < b := by exact_mod_cast hb
  unfold k2 at he
  rw [div_eq_one_iff_eq (by positivity)] at he
  have e1 : (Nat.gcd a b : ℝ) = a := by
    by_contra hne
    have : (Nat.gcd a b : ℝ) < a := lt_of_le_of_ne h1 hne
    nlinarith
  have e2 : (Nat.gcd a b : ℝ) = b := by
    by_contra hne
    have : (Nat.gcd a b : ℝ) < b := lt_of_le_of_ne h2 hne
    nlinarith
  have : (a:ℝ) = b := by linarith
  exact_mod_cast this

theorem s1 : ScaleSimilarity k1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ _; unfold k1; positivity
  · intro a b _ _; unfold k1; rw [Nat.gcd_comm, add_comm]
  · intro a b ha hb; rw [k1aa a ha]; exact k1le a b ha hb
  · intro a b ha hb; rw [k1aa a ha]
    constructor
    · exact k1eq a b ha hb
    · rintro rfl; exact k1aa a ha
  · exact k1aa
  · intro a b c ha hb hc
    have h : (0:ℝ) < a := by exact_mod_cast ha
    have h' : (0:ℝ) < b := by exact_mod_cast hb
    have h'' : (0:ℝ) < c := by exact_mod_cast hc
    unfold k1
    rw [Nat.gcd_mul_right]
    push_cast
    field_simp

theorem s2 : ScaleSimilarity k2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ _; unfold k2; positivity
  · intro a b _ _; unfold k2; rw [Nat.gcd_comm, mul_comm]
  · intro a b ha hb; rw [k2aa a ha]; exact k2le a b ha hb
  · intro a b ha hb; rw [k2aa a ha]
    constructor
    · exact k2eq a b ha hb
    · rintro rfl; exact k2aa a ha
  · exact k2aa
  · intro a b c ha hb hc
    have h : (0:ℝ) < a := by exact_mod_cast ha
    have h' : (0:ℝ) < b := by exact_mod_cast hb
    have h'' : (0:ℝ) < c := by exact_mod_cast hc
    unfold k2
    rw [Nat.gcd_mul_right]
    push_cast
    field_simp

end OMA.W223b

theorem OMA.solution : type_of% @OMA.S_mo_396643.main := ⟨OMA.W223b.s1, OMA.W223b.s2⟩
