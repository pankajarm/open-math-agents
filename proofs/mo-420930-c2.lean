import OMAStatements.S_mo_420930_c2
import Mathlib

namespace P420930
open OMA.S_mo_420930_c2 Finset

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma cne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

lemma weyl_pos (u : G → ℂ) : weyl (fun p : G × AddChar G ℂ => u p.1) = Matrix.diagonal fun x => u (x + x) := by
  ext x y
  simp only [weyl, ← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; field_simp [cne (G := G)]
  · simp

lemma exists_half (h : Odd (Fintype.card G)) : ∃ half : G → G, ∀ x, half x + half x = x := by
  obtain ⟨k, hk⟩ := h
  refine ⟨fun x => (k + 1) • x, fun x => ?_⟩
  rw [← add_nsmul, show k + 1 + (k + 1) = Fintype.card G + 1 by omega, add_nsmul, card_nsmul_eq_zero, zero_add, one_nsmul]

lemma half_inj {half : G → G} (hh : ∀ x, half x + half x = x) {a b : G} (h : a + a = b + b) : a = b := by
  have hs : Function.Surjective (fun x : G => x + x) := fun x => ⟨half x, hh x⟩
  exact Finite.injective_iff_surjective.2 hs h

lemma char_orth (χ ψ : AddChar G ℂ) :
    ∑ d : G, χ d * ψ (-d) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have := AddChar.sum_eq_ite (χ - ψ)
  simp only [sub_eq_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun d _ => by rw [AddChar.sub_apply']; rw [AddChar.map_neg_eq_inv, div_eq_mul_inv]

lemma left {half : G → G} (hh : ∀ x, half x + half x = x) : Function.LeftInverse (wigner half) weyl := by
  intro f
  funext ⟨s, ψ⟩
  have e1 : ∀ d, half (s + d) + half (s - d) = s := fun d => half_inj hh (by
    rw [add_add_add_comm, hh, hh]; abel)
  have e2 : ∀ d, half (s + d) - half (s - d) = d := fun d => half_inj hh (by
    rw [sub_add_sub_comm, hh, hh]; abel)
  simp only [wigner, weyl, e1, e2]
  have : ∀ d : G, (Fintype.card G : ℂ)⁻¹ * (∑ χ : AddChar G ℂ, f (s, χ) * χ d) * ψ (-d)
      = ∑ χ : AddChar G ℂ, (Fintype.card G : ℂ)⁻¹ * f (s, χ) * (χ d * ψ (-d)) := by
    intro d
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ => by ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, char_orth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  field_simp [cne (G := G)]

lemma right {half : G → G} (hh : ∀ x, half x + half x = x) : Function.RightInverse (wigner half) weyl := by
  intro A
  ext x y
  simp only [wigner, weyl]
  have : ∀ χ : AddChar G ℂ, (∑ d : G, A (half (x + y + d)) (half (x + y - d)) * χ (-d)) * χ (x - y)
      = ∑ d : G, A (half (x + y + d)) (half (x + y - d)) * χ (x - y - d) := by
    intro χ
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by rw [sub_eq_add_neg (x - y) d, AddChar.map_add_eq_mul]; ring
  simp only [this]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have a1 : half (x + y + (x - y)) = x := half_inj hh (by rw [hh]; abel)
  have a2 : half (x + y - (x - y)) = y := half_inj hh (by rw [hh]; abel)
  rw [a1, a2]
  field_simp [cne (G := G)]

lemma odd_of_inj (h : Function.Injective (weyl : (G × AddChar G ℂ → ℂ) → Matrix G G ℂ)) :
    Odd (Fintype.card G) := by
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card 2 hodd.two_dvd
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have ht2 : t + t = 0 := by rw [← two_nsmul, ← ht, addOrderOf_nsmul_eq_zero]
  have hns : ¬ Function.Surjective (fun x : G => x + x) := fun hs =>
    ht0 (Finite.injective_iff_surjective.2 hs (by simp [ht2]))
  rw [Function.Surjective] at hns
  push Not at hns
  obtain ⟨s, hs⟩ := hns
  let u : G → ℂ := fun z => if z = s then 1 else 0
  have h1 : weyl (fun p : G × AddChar G ℂ => u p.1) = weyl (fun p : G × AddChar G ℂ => (fun _ => (0:ℂ)) p.1) := by
    rw [weyl_pos, weyl_pos (fun _ => (0:ℂ))]
    congr 1
    funext x
    simp [u, hs x]
  have h2 := congrFun (h h1) (s, 0)
  simp [u] at h2

end P420930

open P420930 OMA.S_mo_420930_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_420930_c2.main := by
  intro G _ _ _
  refine ⟨?_, ?_, weyl_pos, ⟨fun h => odd_of_inj h.1, fun h => ?_⟩, fun h => ?_⟩
  · intro f
    ext x y
    simp only [weyl, Matrix.conjTranspose_apply, star_mul', star_sum, star_inv₀, star_natCast, add_comm y x]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => ?_
    congr 1
    rw [← neg_sub x y, AddChar.map_neg_eq_conj]
    simp
  · rw [weyl_pos (fun _ => (1:ℂ))]; exact Matrix.diagonal_one
  · obtain ⟨half, hh⟩ := exists_half h
    exact ⟨(left hh).injective, (right hh).surjective⟩
  · obtain ⟨half, hh⟩ := exists_half h
    exact ⟨half, hh, left hh, right hh⟩
