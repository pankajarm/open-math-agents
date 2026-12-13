import OMAStatements.S_mo_254615
import Mathlib.Tactic

theorem W7_254615_card_anti (n : ℕ) : n.divisorsAntidiagonal.card = n.divisors.card := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

theorem OMA.solution : type_of% @OMA.S_mo_254615.main := by
  intro n hn
  have hT : ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p => p.1 * p.2 = n)
      = n.divisorsAntidiagonal := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, hn0⟩
      have ha : a ≠ 0 := by rintro rfl; simp at h; omega
      have hb : b ≠ 0 := by rintro rfl; simp at h; omega
      have ha' : a ≤ n := Nat.le_of_dvd hn ⟨b, h.symm⟩
      have hb' : b ≤ n := Nat.le_of_dvd hn ⟨a, by rw [← h, mul_comm]⟩
      exact ⟨⟨⟨by omega, ha'⟩, ⟨by omega, hb'⟩⟩, h⟩
  have hS : ((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        fun p => p.1 * p.2 = (n : ℤ)) = Int.divisorsAntidiag (n : ℤ) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.mem_divisorsAntidiag]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, hn0⟩
      have hx : x ≠ 0 := by rintro rfl; simp at h; omega
      have hy : y ≠ 0 := by rintro rfl; simp at h; omega
      have h1 : |x| * |y| = n := by rw [← abs_mul, h]; simp
      have hx1 : 1 ≤ |x| := Int.one_le_abs hx
      have hy1 : 1 ≤ |y| := Int.one_le_abs hy
      have hxn : |x| ≤ n := by nlinarith
      have hyn : |y| ≤ n := by nlinarith
      rw [abs_le] at hxn hyn
      exact ⟨⟨hxn, hyn⟩, h⟩
  rw [hT, hS, W7_254615_card_anti]
  refine ⟨rfl, ?_⟩
  rw [Int.divisorsAntidiag_natCast, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
    W7_254615_card_anti]
  ring
