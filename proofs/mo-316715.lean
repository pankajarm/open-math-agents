import OMAStatements.S_mo_316715
import Mathlib
-- Credit: @pankajarm

namespace OMA.X286w1c
open OMA.S_mo_316715

@[simp] theorem flInl (i : ℕ) (x y : ℂ) :
    (Sum.inl (x, y) : Plane) ∈ fixedLine i ↔ y = i * x + (i : ℂ)^2 := Iff.rfl
@[simp] theorem flInr (i : ℕ) (d : Option ℂ) :
    (Sum.inr d : Plane) ∈ fixedLine i ↔ d = some (i : ℂ) := Iff.rfl
@[simp] theorem mvInl (t x y : ℂ) :
    (Sum.inl (x, y) : Plane) ∈ moving t ↔ x = 2*t-1 := Iff.rfl
@[simp] theorem mvInr (t : ℂ) (d : Option ℂ) :
    (Sum.inr d : Plane) ∈ moving t ↔ d = none := Iff.rfl
@[simp] theorem fixedMem (p : Plane) : p ∈ fixed ↔ ∃ i : ℕ, i < 7 ∧ p ∈ fixedLine i := Iff.rfl

theorem noThree (p : Plane) (i j k : ℕ) (hi : p ∈ fixedLine i) (hj : p ∈ fixedLine j)
    (hk : p ∈ fixedLine k) : i = j ∨ i = k ∨ j = k := by
  rcases p with ⟨x, y⟩ | d
  · simp only [flInl, flInr] at hi hj hk
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3⟩ := h
    have c1 : (i : ℂ) ≠ j := by exact_mod_cast h1
    have c2 : (i : ℂ) ≠ k := by exact_mod_cast h2
    have c3 : (j : ℂ) ≠ k := by exact_mod_cast h3
    have e1 : x + i + j = 0 := by
      have : ((i : ℂ) - j) * (x + i + j) = 0 := by linear_combination hj - hi
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) c1
      · exact h
    have e2 : x + i + k = 0 := by
      have : ((i : ℂ) - k) * (x + i + k) = 0 := by linear_combination hk - hi
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) c2
      · exact h
    exact c3 (by linear_combination e1 - e2)
  · simp only [flInl, flInr] at hi hj
    left
    rw [hi] at hj
    exact_mod_cast Option.some_injective _ hj

theorem inter0 : fixed ∩ moving 0 = ((Finset.range 6).image
    (fun j : ℕ => (Sum.inl ((-1 : ℂ), (j : ℂ)^2 + j) : Plane)) : Set Plane) := by
  ext p
  rcases p with ⟨x, y⟩ | d
  · simp only [Set.mem_inter_iff, fixedMem, flInl, flInr, mvInl, mvInr,
      Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Sum.inl.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hy⟩, hx⟩
      have hx' : x = -1 := by rw [hx]; ring
      subst hx'
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        refine ⟨0, by norm_num, rfl, ?_⟩
        simp at hy; simp [hy]
      · refine ⟨i - 1, by omega, rfl, ?_⟩
        rw [hy]
        have : ((i - 1 : ℕ) : ℂ) = (i : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        rw [this]; ring
    · rintro ⟨j, hj, rfl, rfl⟩
      refine ⟨⟨j + 1, by omega, ?_⟩, by ring⟩
      push_cast; ring
  · simp only [Set.mem_inter_iff, fixedMem, flInl, flInr, mvInl, mvInr,
      Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨i, _, h1⟩, h2⟩
      rw [h1] at h2; cases h2
    · rintro ⟨j, _, h⟩
      cases h

theorem inter1 : fixed ∩ moving (1/2) = ((Finset.range 7).image
    (fun j : ℕ => (Sum.inl ((0 : ℂ), (j : ℂ)^2) : Plane)) : Set Plane) := by
  ext p
  rcases p with ⟨x, y⟩ | d
  · simp only [Set.mem_inter_iff, fixedMem, flInl, flInr, mvInl, mvInr,
      Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Sum.inl.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hy⟩, hx⟩
      have hx' : x = 0 := by rw [hx]; ring
      subst hx'
      exact ⟨i, hi, rfl, by rw [hy]; ring⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      exact ⟨⟨j, hj, by ring⟩, by ring⟩
  · simp only [Set.mem_inter_iff, fixedMem, flInl, flInr, mvInl, mvInr,
      Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨i, _, h1⟩, h2⟩
      rw [h1] at h2; cases h2
    · rintro ⟨j, _, h⟩
      cases h

theorem card0 : ((Finset.range 6).image
    (fun j : ℕ => (Sum.inl ((-1 : ℂ), (j : ℂ)^2 + j) : Plane))).card = 6 := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
  have h' : ((a ^ 2 + a : ℕ) : ℂ) = ((b ^ 2 + b : ℕ) : ℂ) := by push_cast; exact h
  have h'' : a ^ 2 + a = b ^ 2 + b := by exact_mod_cast h'
  rcases lt_trichotomy a b with hab | hab | hab
  · have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
    omega
  · exact hab
  · have : b ^ 2 < a ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
    omega

theorem card1 : ((Finset.range 7).image
    (fun j : ℕ => (Sum.inl ((0 : ℂ), (j : ℂ)^2) : Plane))).card = 7 := by
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
  have h' : ((a ^ 2 : ℕ) : ℂ) = ((b ^ 2 : ℕ) : ℂ) := by push_cast; exact h
  have h'' : a ^ 2 = b ^ 2 := by exact_mod_cast h'
  exact Nat.pow_left_injective (by norm_num) h''

end OMA.X286w1c

open OMA.X286w1c OMA.S_mo_316715 in
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  refine ⟨noThree, by simp, by norm_num, ?_⟩
  intro χ b hfin hmov hadd hcomp heul
  have key : ∀ t, euler b t = 4 - χ fixed + χ (fixed ∩ moving t) := by
    intro t
    have := heul t; have := hcomp t; have := hadd t; have := hmov t
    linarith
  have e0 : χ (fixed ∩ moving 0) = 6 := by rw [inter0, hfin, card0]; rfl
  have e1 : χ (fixed ∩ moving (1/2)) = 7 := by rw [inter1, hfin, card1]; rfl
  have hE : euler b (1/2) = euler b 0 + 1 := by rw [key, key, e0, e1]; ring
  refine ⟨hE, fun h => ?_⟩
  have : euler b (1/2) = euler b 0 := by simp only [euler, h]
  linarith
