import OMAStatements.S_mo_328436
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_328436.Pf

open OMA.S_mo_328436

section
variable {M : Type*} [AddCommGroup M] (I : IntersectionLattice M)

lemma d_add_l (x y z : M) : I.dot (x + y) z = I.dot x z + I.dot y z := by simp
lemma d_add_r (x y z : M) : I.dot x (y + z) = I.dot x y + I.dot x z := by simp
lemma d_sub_l (x y z : M) : I.dot (x - y) z = I.dot x z - I.dot y z := by simp
lemma d_sub_r (x y z : M) : I.dot x (y - z) = I.dot x y - I.dot x z := by simp
lemma d_smul_l (c : ℤ) (x z : M) : I.dot (c • x) z = c * I.dot x z := by simp
lemma d_smul_r (c : ℤ) (x z : M) : I.dot x (c • z) = c * I.dot x z := by simp

lemma p1 (K_X L_S H A B D : M) :
    let K_S := K_X + L_S
    (twoPaMinusTwo I K_S L_S = 2 * I.dot L_S L_S + I.dot L_S K_X) ∧
    (L_S = (2 : ℤ) • H →
      4 * twoPaMinusTwo I K_S H = 3 * I.dot L_S L_S + 2 * I.dot L_S K_X) ∧
    (L_S = (2 : ℤ) • H → L_S = A + (2 : ℤ) • B →
      4 * (twoPaMinusTwo I K_S H - twoPaMinusTwo I K_S B) =
        I.dot A (L_S + (2 : ℤ) • B + (2 : ℤ) • K_S)) ∧
    (H = B + D →
      twoPaMinusTwo I K_S H - twoPaMinusTwo I K_S B =
        twoPaMinusTwo I K_S D + 2 * I.dot B D) := by
  intro K_S
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [K_S, twoPaMinusTwo, d_add_l, d_add_r]
    have := I.symm L_S K_X; linarith
  · rintro rfl
    simp only [K_S, twoPaMinusTwo, d_add_l, d_add_r, d_smul_l, d_smul_r]
    have := I.symm H K_X; linarith
  · rintro rfl h
    have hA : A = (2 : ℤ) • H - (2 : ℤ) • B := eq_sub_of_add_eq h.symm
    subst hA
    simp only [K_S, twoPaMinusTwo, d_add_l, d_add_r, d_smul_l, d_smul_r, d_sub_l, d_sub_r]
    have := I.symm H K_X; have := I.symm H B; have := I.symm B K_X; linarith
  · rintro rfl
    simp only [K_S, twoPaMinusTwo, d_add_l, d_add_r]
    have := I.symm B D; linarith

lemma diff_id (K H B D : M) (h : H = B + D) :
    twoPaMinusTwo I K H - twoPaMinusTwo I K B = twoPaMinusTwo I K D + 2 * I.dot B D := by
  subst h
  simp only [twoPaMinusTwo, d_add_l, d_add_r]
  have := I.symm B D; linarith

lemma p2a (K_S H B D : M) (hH : HasHodgeIndex I H) (h : H = B + D)
    (hB : 0 < I.dot H B) (hD : 0 < I.dot H D) (hBD : 0 ≤ I.dot B D) :
    1 ≤ I.dot B D ∧
    (-2 ≤ twoPaMinusTwo I K_S D → twoPaMinusTwo I K_S B ≤ twoPaMinusTwo I K_S H) ∧
    ((0 ≤ twoPaMinusTwo I K_S D ∨ 2 ≤ I.dot B D) →
      -2 ≤ twoPaMinusTwo I K_S D → twoPaMinusTwo I K_S B < twoPaMinusTwo I K_S H) := by
  have hid := diff_id I K_S H B D h
  have h1 : 1 ≤ I.dot B D := by
    by_contra hc
    have h0 : I.dot B D = 0 := by omega
    obtain ⟨hHH, hneg⟩ := hH
    have hx := hneg (I.dot H H • B - I.dot H B • H) (by
      simp only [d_sub_r, d_smul_r]; ring)
    simp only [d_sub_l, d_sub_r, d_smul_l, d_smul_r] at hx
    have sHB := I.symm H B
    subst h
    simp only [d_add_l, d_add_r] at hx hB hD hHH sHB
    have := I.symm B D
    have e1 : I.dot D B = 0 := by linarith
    simp only [h0, e1, add_zero, zero_add] at hx hB hD hHH
    nlinarith [mul_pos (mul_pos hB hD) hHH]
  refine ⟨h1, fun h2 => by linarith, fun h3 h2 => by rcases h3 with h3 | h3 <;> linarith⟩

lemma p2b (K_S L_S H A B : M) (h1 : L_S = (2 : ℤ) • H) (h2 : L_S = A + (2 : ℤ) • B)
    (hAL : 0 < I.dot A L_S) (hAB : 0 ≤ I.dot A B) (hAK : 0 ≤ I.dot A K_S) :
    twoPaMinusTwo I K_S B < twoPaMinusTwo I K_S H := by
  subst h1
  have hA : A = (2 : ℤ) • H - (2 : ℤ) • B := eq_sub_of_add_eq h2.symm
  subst hA
  simp only [twoPaMinusTwo, d_add_l, d_add_r, d_smul_l, d_smul_r, d_sub_l, d_sub_r] at *
  have := I.symm H B; have := I.symm H K_S; have := I.symm B K_S
  linarith

lemma p3 (H_S C C' : M) (d e : ℤ) (hd : I.dot H_S H_S = d) (hC : C + C' = e • H_S) :
    let K_S := (d - 4) • H_S
    let n := I.dot C H_S
    let n' := I.dot C' H_S
    n + n' = d * e ∧
    twoPaMinusTwo I K_S C - twoPaMinusTwo I K_S C' = (n - n') * (d + e - 4) := by
  intro K_S n n'
  have hC' : C' = e • H_S - C := eq_sub_of_add_eq' hC
  subst hC'
  simp only [K_S, n, n', twoPaMinusTwo, d_add_l, d_add_r, d_smul_l, d_smul_r, d_sub_l,
    d_sub_r, hd]
  have := I.symm C H_S
  constructor
  · ring
  · ring_nf; rw [this]; ring

end

lemma p2c : HasHodgeIndex p2Lattice 2 ∧
        (2 : ℤ) = 1 + 1 ∧
        0 < p2Lattice.dot 2 1 ∧
        twoPaMinusTwo p2Lattice (-3) 1 = twoPaMinusTwo p2Lattice (-3) 2 ∧
        twoPaMinusTwo p2Lattice (-3) 1 = -2 := by
  refine ⟨⟨by decide, fun x hx => ?_⟩, rfl, by decide, by decide, by decide⟩
  have : (2 : ℤ) * x = 0 := hx
  have : x = 0 := by omega
  subst this; decide

lemma cub : ∃ (H_S C C' : Fin 7 → ℤ),
        cubicSurfaceLattice.dot H_S H_S = 3 ∧
        C + C' = (2 : ℤ) • H_S ∧
        cubicSurfaceLattice.dot C H_S = 2 ∧
        cubicSurfaceLattice.dot C' H_S = 4 ∧
        twoPaMinusTwo cubicSurfaceLattice (-H_S) C = -4 ∧
        twoPaMinusTwo cubicSurfaceLattice (-H_S) C' = -2 := by
  refine ⟨![3, -1, -1, -1, -1, -1, -1], ![0, 1, 1, 0, 0, 0, 0], ![6, -3, -3, -2, -2, -2, -2],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · ext i; fin_cases i <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl

end OMA.S_mo_328436.Pf

open OMA.S_mo_328436 OMA.S_mo_328436.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_328436.main :=
  ⟨fun I K_X L_S H A B D => p1 I K_X L_S H A B D,
   ⟨fun I K_S H B D => p2a I K_S H B D, fun I K_S L_S H A B => p2b I K_S L_S H A B, p2c⟩,
   ⟨fun I H_S C C' d e => p3 I H_S C C' d e, cub⟩⟩
