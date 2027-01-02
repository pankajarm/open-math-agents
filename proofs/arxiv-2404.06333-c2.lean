import OMAStatements.S_arxiv_2404_06333_c2
import Mathlib

namespace W03SQFT

theorem key (A : Type) [CommRing A] (Δ : Aˣ) (R : Subring A)
    (h24 : ((Δ ^ (24 : ℤ) : Aˣ) : A) ∈ R)
    (h16 : ∀ k : ℤ, (k : A) * ((Δ ^ (-16 : ℤ) : Aˣ) : A) ∈ R → (3 : ℤ) ∣ k)
    (h12 : ∀ k : ℤ, (k : A) * ((Δ ^ (-12 : ℤ) : Aˣ) : A) ∈ R → (2 : ℤ) ∣ k)
    (d : ℤ) (hd : ((Δ ^ d : Aˣ) : A) ∈ R) (hnd : ((Δ ^ (-d) : Aˣ) : A) ∈ R) :
    (24 : ℤ) ∣ d := by
  set S : ℤ → Prop := fun n => ((Δ ^ n : Aˣ) : A) ∈ R with hS
  have hadd : ∀ a b, S a → S b → S (a + b) := by
    intro a b ha hb
    simp only [hS, zpow_add, Units.val_mul] at *
    exact R.mul_mem ha hb
  have hnat : ∀ a, S a → ∀ m : ℕ, S (a * m) := by
    intro a ha m
    induction m with
    | zero => simp [hS, R.one_mem]
    | succ m ih =>
      have := hadd _ _ ih ha
      simpa [mul_add] using this
  have hz : ∀ a, S a → S (-a) → ∀ z : ℤ, S (a * z) := by
    intro a ha hna z
    rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
    · exact hnat a ha m
    · have := hnat (-a) hna m
      simpa [mul_neg, neg_mul] using this
  by_cases hd0 : d = 0
  · simp [hd0]
  have hdz : ∀ z : ℤ, S (d * z) := hz d hd hnd
  -- S (-24)
  have hm24 : S (-24) := by
    have h1 : S (24 * ((d.natAbs - 1 : ℕ) : ℤ)) := hnat 24 h24 _
    have h2 : S (d * (-24 * d.sign)) := hdz _
    have h3 := hadd _ _ h1 h2
    have hpos : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd0
    have e1 : d * (-24 * d.sign) = -24 * (d.natAbs : ℤ) := by
      rw [show d * (-24 * d.sign) = -24 * (d * d.sign) by ring, Int.mul_sign_self]
    rw [e1] at h3
    have e2 : 24 * ((d.natAbs - 1 : ℕ) : ℤ) + -24 * (d.natAbs : ℤ) = -24 := by
      rw [Nat.cast_sub hpos]; ring
    rwa [e2] at h3
  have h24z : ∀ z : ℤ, S (24 * z) := hz 24 h24 hm24
  have hg : ∀ z : ℤ, S ((Int.gcd d 24 : ℤ) * z) := by
    intro z
    rw [Int.gcd_eq_gcd_ab d 24]
    have := hadd _ _ (hdz (Int.gcdA d 24 * z)) (h24z (Int.gcdB d 24 * z))
    convert this using 1
    ring
  by_contra hndvd
  have hgd : (Int.gcd d 24 : ℤ) ∣ d := Int.gcd_dvd_left d 24
  have hg24 : Int.gcd d 24 ∣ 24 := by
    have := Int.gcd_dvd_right d 24
    exact_mod_cast this
  have hgne : Int.gcd d 24 ≠ 24 := by
    intro h
    rw [h] at hgd
    exact hndvd (by exact_mod_cast hgd)
  have hcase : Int.gcd d 24 ∣ 12 ∨ Int.gcd d 24 ∣ 16 := by
    have hle : Int.gcd d 24 ≤ 24 := Nat.le_of_dvd (by norm_num) hg24
    generalize Int.gcd d 24 = g at hle hg24 hgne
    interval_cases g <;> omega
  rcases hcase with h | h
  · obtain ⟨c, hc⟩ := h
    have := hg (-c)
    have e : ((Int.gcd d 24 : ℕ) : ℤ) * -c = -12 := by
      have : ((Int.gcd d 24 : ℕ) : ℤ) * c = 12 := by exact_mod_cast hc.symm
      linarith [this, show ((Int.gcd d 24 : ℕ) : ℤ) * -c = -(((Int.gcd d 24 : ℕ) : ℤ) * c) by ring]
    rw [e] at this
    have h2 := h12 1 (by simpa [hS] using this)
    norm_num at h2
  · obtain ⟨c, hc⟩ := h
    have := hg (-c)
    have e : ((Int.gcd d 24 : ℕ) : ℤ) * -c = -16 := by
      have : ((Int.gcd d 24 : ℕ) : ℤ) * c = 16 := by exact_mod_cast hc.symm
      linarith [this, show ((Int.gcd d 24 : ℕ) : ℤ) * -c = -(((Int.gcd d 24 : ℕ) : ℤ) * c) by ring]
    rw [e] at this
    have h3 := h16 1 (by simpa [hS] using this)
    norm_num at h3

end W03SQFT

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_06333_c2.main := by
  intro A _ Δ R h24 h16 h12 d hd hnd
  exact W03SQFT.key A Δ R h24 h16 h12 d hd hnd
