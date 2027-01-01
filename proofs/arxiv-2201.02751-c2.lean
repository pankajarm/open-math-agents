import OMAStatements.S_arxiv_2201_02751_c2
import Mathlib

namespace CubeNorm

open Polynomial

lemma key (p : ℕ) [Fact p.Prime] (hno : ∀ x : ZMod p, x ^ 3 ≠ 2) (a b c : ZMod p)
    (hD : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  set f : (ZMod p)[X] := X ^ 3 - C 2 with hf
  have hfdeg : f.natDegree = 3 := natDegree_X_pow_sub_C
  have hfdeg' : f.degree = 3 := degree_X_pow_sub_C (by norm_num) _
  have hirr : Irreducible f := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hfdeg]; decide) fun x hx => ?_
    apply hno x
    have := hx.eq_zero
    simp [f] at this
    exact sub_eq_zero.1 this
  set α : (ZMod p)[X] := C a + C b * X + C c * X ^ 2 with hα
  set β : (ZMod p)[X] := C (a ^ 2 - 2 * b * c) + C (2 * c ^ 2 - a * b) * X + C (b ^ 2 - a * c) * X ^ 2
    with hβ
  have hid : α * β = C (a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c) +
      f * (C (b ^ 3 - 2 * a * b * c + 2 * c ^ 3) + C (c * (b ^ 2 - a * c)) * X) := by
    simp only [hα, hβ, hf, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hD, map_zero, zero_add] at hid
  have hdvd : f ∣ α * β := ⟨_, hid⟩
  have hlt : ∀ g : (ZMod p)[X], g.natDegree ≤ 2 → g.degree < f.degree := by
    intro g hg
    rw [hfdeg']
    calc g.degree ≤ 2 := degree_le_of_natDegree_le hg
      _ < 3 := by decide
  rcases hirr.prime.dvd_or_dvd hdvd with h | h
  · have h0 : α = 0 := eq_zero_of_dvd_of_degree_lt h (hlt _ (by rw [hα]; compute_degree))
    have e0 := congrArg (coeff · 0) h0
    have e1 := congrArg (coeff · 1) h0
    have e2 := congrArg (coeff · 2) h0
    simp only [hα, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at e0 e1 e2
    norm_num at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  · have h0 : β = 0 := eq_zero_of_dvd_of_degree_lt h (hlt _ (by rw [hβ]; compute_degree))
    have e0 := congrArg (coeff · 0) h0
    have e1 := congrArg (coeff · 1) h0
    have e2 := congrArg (coeff · 2) h0
    simp only [hβ, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow] at e0 e1 e2
    norm_num at e0 e1 e2
    by_cases hc : c = 0
    · subst hc
      simp at e0 e2
      exact ⟨e0, e2, rfl⟩
    · exfalso
      apply hno (b / c)
      rw [div_pow]
      rw [div_eq_iff (pow_ne_zero 3 hc)]
      have e1' : 2 * c ^ 2 = a * b := sub_eq_zero.1 e1
      have e2' : b ^ 2 = a * c := sub_eq_zero.1 e2
      linear_combination b * e2' - c * e1'

end CubeNorm

open CubeNorm in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02751_c2.main := by
  intro p hp a b c hD
  have := Fact.mk hp
  by_contra hno
  push Not at hno
  have hD' : ((a : ZMod p)) ^ 3 + 2 * (b : ZMod p) ^ 3 + 4 * (c : ZMod p) ^ 3
      - 6 * (a : ZMod p) * (b : ZMod p) * (c : ZMod p) = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hD
    simp only [OMA.S_arxiv_2201_02751_c2.D3] at this
    push_cast at this
    rw [this]; exact ZMod.natCast_self p
  obtain ⟨ha, hb, hc⟩ := key p hno _ _ _ hD'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb hc
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  simp only [OMA.S_arxiv_2201_02751_c2.D3] at hD
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  set E := a' ^ 3 + 2 * b' ^ 3 + 4 * c' ^ 3 - 6 * a' * b' * c'
  have h1 : (p : ℤ) * ((p : ℤ) ^ 2 * E - 1) = 0 := by linear_combination hD
  have h2 : (p : ℤ) ^ 2 * E = 1 := by
    rcases mul_eq_zero.1 h1 with h | h
    · omega
    · linarith
  rcases le_or_gt E 0 with hE | hE
  · nlinarith
  · nlinarith
