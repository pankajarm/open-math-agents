import OMAStatements.S_oeis_a054977_c2
import Mathlib


namespace A54977
open OMA.S_oeis_a054977_c2

lemma a0 : a 0 = 2 := rfl
lemma as (n : ℕ) : a (n + 1) = 1 := rfl

lemma s5 : (2 : ℝ) < √5 ∧ √5 < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma fl : ⌊Real.goldenRatio⌋ = 1 := by
  obtain ⟨h1, h2⟩ := s5
  rw [Int.floor_eq_iff, Real.goldenRatio]
  constructor <;> push_cast <;> linarith

lemma fx : ⌊(3 + √5) / 2⌋ = 2 := by
  obtain ⟨h1, h2⟩ := s5
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith

lemma inv1 : (Real.goldenRatio - 1)⁻¹ = Real.goldenRatio := by
  have h : (Real.goldenRatio - 1) * Real.goldenRatio = 1 := by
    have := Real.goldenRatio_sq
    linear_combination this
  exact inv_eq_of_mul_eq_one_right h

lemma fr : (Int.fract Real.goldenRatio)⁻¹ = Real.goldenRatio := by
  rw [Int.fract, fl, Int.cast_one, inv1]

lemma fr' : (Int.fract ((3 + √5) / 2))⁻¹ = Real.goldenRatio := by
  have : (3 + √5) / 2 - ((2 : ℤ) : ℝ) = Real.goldenRatio - 1 := by
    rw [Real.goldenRatio]; push_cast; ring
  rw [Int.fract, fx, this, inv1]

lemma head (v : ℝ) (h : (Int.fract v)⁻¹ = Real.goldenRatio) :
    (GenContFract.of v).s.get? 0 = some ⟨1, 1⟩ := by
  have hne : Int.fract v ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at h
    exact Real.goldenRatio_ne_zero h.symm
  have := GenContFract.of_s_head hne
  rw [h, fl] at this
  rw [Int.cast_one] at this
  exact this

lemma phi (n : ℕ) : (GenContFract.of Real.goldenRatio).s.get? n = some ⟨1, 1⟩ := by
  induction n with
  | zero => exact head _ fr
  | succ n ih => rw [GenContFract.of_s_succ, fr, ih]

lemma cf : (GenContFract.of ((3 + √5) / 2)).h = (a 0 : ℝ) ∧
    ∀ n : ℕ, (GenContFract.of ((3 + √5) / 2)).s.get? n = some ⟨1, (a (n + 1) : ℝ)⟩ := by
  constructor
  · rw [GenContFract.of_h_eq_floor, fx, a0]; norm_num
  · intro n
    rw [as, Nat.cast_one]
    cases n with
    | zero => exact head _ fr'
    | succ n => rw [GenContFract.of_s_succ, fr', phi]

lemma bern (n : ℕ) : (bernoulli (2 * n + 1)).den = a n := by
  cases n with
  | zero => rw [bernoulli_one]; rw [a0]; norm_num
  | succ n =>
    rw [bernoulli_eq_zero_of_odd ⟨_, rfl⟩ (by omega)]; rfl

lemma dec : HasSum (fun n : ℕ => (a n : ℝ) / 10 ^ (n + 1)) (19 / 90) := by
  have h1 : HasSum (fun n : ℕ => (1 / 10 : ℝ) * (1 / 10) ^ n) ((1 / 10) * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h2 := h1.add (hasSum_ite_eq 0 (1 / 10 : ℝ))
  convert h2 using 1
  · funext n
    cases n with
    | zero => norm_num [a0]
    | succ n => rw [as]; simp [pow_succ]; ring
  · norm_num

lemma at1 (k j : ℕ) : akiyamaTanigawa (fun n => (a n : ℤ)) (k + 1) j = if j = 0 then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [akiyamaTanigawa]
    cases j with
    | zero => simp [a]
    | succ j => simp [a]
  | succ k ih =>
    rw [akiyamaTanigawa, ih, ih]
    cases j with
    | zero => simp
    | succ j => simp

lemma at2 (k : ℕ) : akiyamaTanigawa (fun n => (a n : ℤ)) k 0 = a k := by
  cases k with
  | zero => rfl
  | succ k => rw [at1]; simp [a]
end A54977

theorem OMA.solution : type_of% @OMA.S_oeis_a054977_c2.main :=
  ⟨A54977.cf, A54977.bern, A54977.dec, A54977.at2⟩
