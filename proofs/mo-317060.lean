import OMAStatements.S_mo_317060
import Mathlib
-- Credit: @pankajarm

namespace X229w1A
open OMA.S_mo_317060

theorem quad_part (t n : Int) :
    quadDisc t n = t * t - 4 * n ∧
      (∀ u y : Int, quadElemDisc t n (u, y) = y * y * quadDisc t n) ∧
      (∀ y : Int, y ≠ 0 → 1 ≤ y * y) ∧
      quadElemDisc t n (0, 1) = quadDisc t n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [quadDisc, det2, quadTr, quadMul]; ring
  · intro u y; simp only [quadElemDisc, quadDisc, det2, quadTr, quadMul]; ring
  · intro y hy; nlinarith [mul_self_pos.mpr hy]
  · simp only [quadElemDisc, quadDisc, det2, quadTr, quadMul]

theorem sum_ones : ∀ (N : Nat) (ι : Fin N → Int), (∀ k, ι k = 1) → sumFin ι = (N : Int)
  | 0, _, _ => rfl
  | N + 1, ι, h => by
    simp only [sumFin]
    rw [sum_ones N _ (fun k => h _), h]; push_cast; ring

theorem sum_ineq : ∀ (N : Nat) (ι : Fin N → Int) (hasCid2 : Fin N → Bool),
      (∀ k, 1 ≤ ι k) →
      (∀ k, hasCid2 k = true → 4 ≤ ι k) →
      (N : Int) + 3 * sumFin (fun k => if hasCid2 k = true then 1 else 0) ≤ sumFin ι
  | 0, _, _, _, _ => by simp [sumFin]
  | N + 1, ι, hc, h1, h4 => by
    simp only [sumFin]
    have ih := sum_ineq N (fun i => ι i.castSucc) (fun i => hc i.castSucc)
      (fun k => h1 _) (fun k hk => h4 _ hk)
    have a1 := h1 ⟨N, Nat.lt_succ_self N⟩
    have a4 := h4 ⟨N, Nat.lt_succ_self N⟩
    push_cast
    cases hN : hc ⟨N, Nat.lt_succ_self N⟩
    · simp only [Bool.false_eq_true, if_false]; linarith
    · simp only [if_true]; linarith [a4 hN]

theorem cubic_ring (a b c d : Int) :
      (∀ x y, cubicMul a b c d x y = cubicMul a b c d y x) ∧
      (∀ x y z, cubicMul a b c d (cubicMul a b c d x y) z =
        cubicMul a b c d x (cubicMul a b c d y z)) ∧
      (∀ x, cubicMul a b c d ⟨1, 0, 0⟩ x = x) ∧
      (∀ x y z, cubicMul a b c d x (cubicAdd y z) =
        cubicAdd (cubicMul a b c d x y) (cubicMul a b c d x z)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩
    simp only [cubicMul, CubicElem.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ ⟨z0, z1, z2⟩
    simp only [cubicMul, CubicElem.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨x0, x1, x2⟩
    simp only [cubicMul, CubicElem.mk.injEq]; refine ⟨by ring, by ring, by ring⟩
  · rintro ⟨x0, x1, x2⟩ ⟨y0, y1, y2⟩ ⟨z0, z1, z2⟩
    simp only [cubicMul, cubicAdd, CubicElem.mk.injEq]; refine ⟨by ring, by ring, by ring⟩

theorem cubic_disc (a b c d : Int) : cubicDisc a b c d =
        b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
        - 27 * a * a * d * d + 18 * a * b * c * d := by
  simp only [cubicDisc, det3, cubicTr, cubicMul]; ring

set_option maxHeartbeats 4000000 in
theorem cubic_elem_disc (a b c d u x y : Int) :
        cubicElemDisc a b c d ⟨u, x, y⟩ =
          cubicIndex a b c d x y * cubicIndex a b c d x y * cubicDisc a b c d := by
  simp only [cubicElemDisc, cubicDisc, det3, cubicTr, cubicMul, cubicIndex]; ring

theorem cubic_ring_full (a b c d : Int) :
      (∀ x y, cubicMul a b c d x y = cubicMul a b c d y x) ∧
      (∀ x y z, cubicMul a b c d (cubicMul a b c d x y) z =
        cubicMul a b c d x (cubicMul a b c d y z)) ∧
      (∀ x, cubicMul a b c d ⟨1, 0, 0⟩ x = x) ∧
      (∀ x y z, cubicMul a b c d x (cubicAdd y z) =
        cubicAdd (cubicMul a b c d x y) (cubicMul a b c d x z)) ∧
      cubicDisc a b c d =
        b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
        - 27 * a * a * d * d + 18 * a * b * c * d ∧
      (∀ u x y : Int,
        cubicElemDisc a b c d ⟨u, x, y⟩ =
          cubicIndex a b c d x y * cubicIndex a b c d x y * cubicDisc a b c d) := by
  obtain ⟨h1, h2, h3, h4⟩ := cubic_ring a b c d
  exact ⟨h1, h2, h3, h4, cubic_disc a b c d, fun u x y => cubic_elem_disc a b c d u x y⟩

end X229w1A

namespace X229w1A
open OMA.S_mo_317060

theorem idx_two (a b c d : Int) :
    (∀ x y : Int, 2 ∣ cubicIndex a b c d x y) ↔ (2 ∣ a ∧ 2 ∣ d ∧ 2 ∣ (b + c)) := by
  constructor
  · intro h
    have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    simp only [cubicIndex] at h10 h01 h11
    norm_num at h10 h01 h11
    refine ⟨h10, h01, ?_⟩
    have : b + c = (a + b + c + d) - a - d := by ring
    rw [this]; exact dvd_sub (dvd_sub h11 h10) h01
  · rintro ⟨ha, hd, hbc⟩ x y
    have key : ∀ z : ℤ, 2 ∣ z ↔ (z : ZMod 2) = 0 := fun z => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num
    rw [key] at ha hd hbc ⊢
    simp only [cubicIndex]
    push_cast at ha hd hbc ⊢
    generalize (a : ZMod 2) = A at *
    generalize (b : ZMod 2) = B at *
    generalize (c : ZMod 2) = C at *
    generalize (d : ZMod 2) = D at *
    generalize (x : ZMod 2) = X
    generalize (y : ZMod 2) = Y
    revert A B C D X Y
    decide

theorem sq_ge_one (z : Int) (h : z ≠ 0) : 1 ≤ z * z := by
  nlinarith [mul_self_pos.mpr h]

theorem sq_ge_four (z : Int) (h : z ≠ 0) (h2 : 2 ∣ z) : 4 ≤ z * z := by
  obtain ⟨k, rfl⟩ := h2
  have hk : k ≠ 0 := by rintro rfl; simp at h
  nlinarith [mul_self_pos.mpr hk]

theorem odd_part (a b c d p : Int) (hp : ∀ z : Int, p ∣ 2 * z → p ∣ z)
    (h : ∀ x y : Int, p ∣ cubicIndex a b c d x y) : p ∣ a ∧ p ∣ b ∧ p ∣ c ∧ p ∣ d := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have hm := h (-1) 1
  simp only [cubicIndex] at h10 h01 h11 hm
  norm_num at h10 h01 h11 hm
  have hb : p ∣ 2 * b := by
    have : 2 * b = (a + b + c + d) + (-a + b + -c + d) - 2 * d := by ring
    rw [this]; exact dvd_sub (dvd_add h11 (by simpa [cubicIndex] using hm)) (dvd_mul_of_dvd_right h01 2)
  have hc : p ∣ 2 * c := by
    have : 2 * c = (a + b + c + d) - (-a + b + -c + d) - 2 * a := by ring
    rw [this]; exact dvd_sub (dvd_sub h11 (by simpa [cubicIndex] using hm)) (dvd_mul_of_dvd_right h10 2)
  exact ⟨h10, hp b hb, hp c hc, h01⟩

end X229w1A

namespace X229w1A
open OMA.S_mo_317060

theorem sqfree23 : ∀ m : Int, m * m ∣ cubicDisc 1 0 (-1) 1 → m = 1 ∨ m = -1 := by
  intro m h
  rw [cubic_disc] at h; norm_num at h
  have hp : 0 < m * m := by
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num at h
    · exact mul_self_pos.mpr hm
  have hle := Int.le_of_dvd (by norm_num) h
  have h1 : m ≤ 4 := by nlinarith
  have h2 : -4 ≤ m := by nlinarith
  interval_cases m <;> first | omega | (norm_num at h)

theorem sqfree503 : ∀ m : Int, m * m ∣ cubicDisc 2 1 (-1) 2 → m = 1 ∨ m = -1 := by
  intro m h
  rw [cubic_disc] at h; norm_num at h
  have hp : 0 < m * m := by
    rcases eq_or_ne m 0 with rfl | hm
    · norm_num at h
    · exact mul_self_pos.mpr hm
  have hle := Int.le_of_dvd (by norm_num) h
  have h1 : m ≤ 22 := by nlinarith
  have h2 : -22 ≤ m := by nlinarith
  interval_cases m <;> first | omega | (norm_num at h)

theorem final : type_of% @OMA.S_mo_317060.main := by
  refine ⟨quad_part, sum_ones, cubic_ring_full, ?_, ?_⟩
  · intro a b c d
    refine ⟨idx_two a b c d, ?_, fun p hp h => odd_part a b c d p hp h⟩
    intro ha hd hbc x y hne
    exact sq_ge_four _ hne ((idx_two a b c d).mpr ⟨ha, hd, hbc⟩ x y)
  · refine ⟨⟨by rw [cubic_disc]; norm_num, sqfree23, ?_⟩,
      ⟨by rw [cubic_disc]; norm_num, sqfree503, ?_⟩, sum_ineq⟩
    · exact ⟨fun x y h => sq_ge_one _ h, 1, 0, by norm_num [cubicIndex], by norm_num [cubicIndex]⟩
    · refine ⟨fun x y h => sq_ge_four _ h ((idx_two 2 1 (-1) 2).mpr ⟨by norm_num, by norm_num, by norm_num⟩ x y), 1, 0, by norm_num [cubicIndex], by norm_num [cubicIndex]⟩

end X229w1A

theorem OMA.solution : type_of% @OMA.S_mo_317060.main := X229w1A.final
