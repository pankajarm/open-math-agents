import OMAStatements.S_mo_415015
import Mathlib

namespace OMA_H_O
open OMA.S_mo_415015 MeasureTheory Finset

noncomputable def cells : Finset (ℤ × ℤ) :=
  (Icc 0 1 ×ˢ Icc (-5) 4) ∪ (({2} : Finset ℤ) ×ˢ Icc (-4) 3) ∪
    (({3} : Finset ℤ) ×ˢ Icc (-3) 2) ∪ (({4} : Finset ℤ) ×ˢ ({0} : Finset ℤ))

lemma cells_card : cells.card = 35 := by decide

noncomputable def cell (p : Pt) : ℤ × ℤ := (⌊(p.1 - 1/8) * 16⌋, ⌊p.2 * 13⌋)

lemma cell_mem {p : Pt} (hp : cap p) : cell p ∈ cells := by
  obtain ⟨x, y⟩ := p
  obtain ⟨h1, h2⟩ := hp
  simp only [dot] at h1 h2
  have hx0 : (0:ℤ) ≤ ⌊(x - 1/8) * 16⌋ := Int.floor_nonneg.mpr (by linarith)
  have hx3 : x ≤ 3/8 := by nlinarith [mul_self_nonneg y]
  have hx4 : ⌊(x - 1/8) * 16⌋ < 5 := Int.floor_lt.mpr (by push_cast; linarith)
  have hl := Int.floor_le ((x - 1/8) * 16)
  have key : ∀ (m : ℤ) (b : ℝ), 0 ≤ b → y * y ≤ b * b → b * 13 < m →
      -m ≤ ⌊y * 13⌋ ∧ ⌊y * 13⌋ < m := by
    intro m b hb hy hm
    have := abs_le_of_sq_le_sq' (by nlinarith : y ^ 2 ≤ b ^ 2) hb
    exact ⟨Int.le_floor.mpr (by push_cast; linarith), Int.floor_lt.mpr (by linarith)⟩
  simp only [cell, cells, mem_union, mem_product, mem_Icc, mem_singleton]
  generalize ⌊(x - 1/8) * 16⌋ = n at *
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> push_cast at hl
  · have := key 5 (3/8) (by norm_num) (by nlinarith) (by norm_num)
    omega
  · have := key 5 (3/8) (by norm_num) (by nlinarith) (by norm_num)
    omega
  · have := key 4 (3/10) (by norm_num) (by nlinarith) (by norm_num)
    omega
  · have := key 3 (22/100) (by norm_num) (by nlinarith) (by norm_num)
    omega
  · have hy : y = 0 := by
      have : y * y ≤ 0 := by nlinarith
      exact mul_self_eq_zero.mp (le_antisymm this (mul_self_nonneg y))
    subst hy
    simp

lemma floor_close {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : (a - b)^2 < 1 := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sq_abs]
  nlinarith [abs_nonneg (a - b)]

lemma hit_of_cell {p q : Pt} (h : cell p = cell q) : hit p q = 1 := by
  simp only [cell, Prod.mk.injEq] at h
  have h1 := floor_close h.1
  have h2 := floor_close h.2
  rw [hit, if_pos]
  nlinarith

lemma hit_ge (p q : Pt) : (if cell p = cell q then (1:ℝ) else 0) ≤ hit p q := by
  split_ifs with h
  · rw [hit_of_cell h]
  · rw [hit]; split_ifs <;> norm_num

lemma count (x : Obs → Pt) (hx : ∀ i, cap (x i)) :
    160 ≤ ∑ i, ∑ j, hit (x i) (x j) := by
  have h1 : ∑ i, ∑ j, (if cell (x i) = cell (x j) then (1:ℝ) else 0)
      ≤ ∑ i, ∑ j, hit (x i) (x j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hit_ge (x i) (x j)
  refine le_trans ?_ h1
  let n : ℤ × ℤ → ℝ := fun s => ∑ i, if cell (x i) = s then (1:ℝ) else 0
  have h2 : ∑ i, ∑ j, (if cell (x i) = cell (x j) then (1:ℝ) else 0)
      = ∑ s ∈ cells, n s ^ 2 := by
    simp only [n, sq, sum_mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single (cell (x i))]
    · simp [eq_comm]
    · intro s _ hs
      simp [hs.symm]
    · intro h; exact absurd (cell_mem (hx i)) h
  have h3 : ∑ s ∈ cells, n s = 80 := by
    simp only [n]
    rw [sum_comm]
    have h5 : ∀ i, (∑ s ∈ cells, if cell (x i) = s then (1:ℝ) else 0) = 1 := by
      intro i
      rw [sum_ite_eq, if_pos (cell_mem (hx i))]
    rw [sum_congr rfl fun i _ => h5 i]
    simp
  have h4 := sq_sum_le_card_mul_sum_sq (s := cells) (f := n)
  rw [h3, cells_card] at h4
  rw [h2]
  push_cast at h4
  linarith

lemma stationary (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → Obs → Pt) (P : ℕ → ℝ) (hc : ∀ ω i, cap (X ω i))
    (hi : ∀ i j, Integrable (fun ω => hit (X ω i) (X ω j)) μ)
    (hP : ∀ i j, ∫ ω, hit (X ω i) (X ω j) ∂μ = P (gap i j)) :
    1/79 ≤ ((∑ i : Obs, ∑ j : Obs, P (gap i j)) - 80)/6320 := by
  have hs : ∑ i : Obs, ∑ j : Obs, P (gap i j)
      = ∫ ω, ∑ i, ∑ j, hit (X ω i) (X ω j) ∂μ := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hi i j]
    exact sum_congr rfl fun j _ => (hP i j).symm
  have h : (160:ℝ) ≤ ∫ ω, ∑ i, ∑ j, hit (X ω i) (X ω j) ∂μ := by
    have := integral_mono (μ := μ) (integrable_const (160:ℝ))
      (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hi i j)
      (fun ω => count (X ω) (hc ω))
    simpa using this
  rw [hs]
  linarith

lemma orbit : ∃ h : ℝ, 1/8 < h ∧ 2*h^2 = 9/64 ∧
    let a := h-1/8
    let L := 2*a+2*h
    flight (1/8,h) (1,0) a (h,h) (0,-1) ∧
    flight (h,h) (0,-1) (2*h) (h,-h) (-1,0) ∧
    flight (h,-h) (-1,0) a (1/8,-h) (1,0) ∧
    flight (1/8,-h) (1,0) a (h,-h) (0,1) ∧
    flight (h,-h) (0,1) (2*h) (h,h) (-1,0) ∧
    flight (h,h) (-1,0) a (1/8,h) (1,0) ∧
    ∀ k : ℕ, let T := (2*(k:ℝ)+1)*L; ∃ s t : ℝ, ∃ x y z : Pt,
        atTime h s x ∧ atTime h (s+T) x ∧ hit x x = 1 ∧
        atTime h t y ∧ atTime h (t+T) z ∧ hit y z = 0 := by
  have h2 : 2 * (Real.sqrt (9/128))^2 = 9/64 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h0 := Real.sqrt_nonneg (9/128)
  generalize Real.sqrt (9/128) = h at *
  have h1 : 1/8 < h := by nlinarith
  refine ⟨h, h1, h2, ?_⟩
  intro a L
  have ha : a = h - 1/8 := rfl
  have hL : L = 2*a+2*h := rfl
  clear_value a L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by linarith, by norm_num [dot], by simp [move, ha], Or.inr ⟨h1, ?_, ?_, ?_⟩, ?_⟩
    · simp only [dot]; linarith
    · simp only [dot]; linarith
    · simp only [dot]; ext <;> simp only <;> linarith
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], ?_, Or.inr ⟨h1, ?_, ?_, ?_⟩, ?_⟩
    · simp only [move]; ext <;> simp only <;> ring
    · simp only [dot]; linarith
    · simp only [dot]; linarith
    · simp only [dot]; ext <;> simp only <;> linarith
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], ?_, Or.inl ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [move, ha]; ext <;> simp only <;> ring
    · simp only [dot]; linarith
    · norm_num
    · norm_num
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], by simp [move, ha], Or.inr ⟨h1, ?_, ?_, ?_⟩, ?_⟩
    · simp only [dot]; linarith
    · simp only [dot]; linarith
    · simp only [dot]; ext <;> simp only <;> linarith
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], ?_, Or.inr ⟨h1, ?_, ?_, ?_⟩, ?_⟩
    · simp only [move]; ext <;> simp only <;> ring
    · simp only [dot]; linarith
    · simp only [dot]; linarith
    · simp only [dot]; ext <;> simp only <;> linarith
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · refine ⟨by linarith, by norm_num [dot], ?_, Or.inl ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
    · simp only [move, ha]; ext <;> simp only <;> ring
    · simp only [dot]; linarith
    · norm_num
    · norm_num
    · intro t t0 t1
      simp only [free, move, dot]
      constructor <;> nlinarith
  · intro k T
    have hT : T = (2*(k:ℝ)+1)*L := rfl
    clear_value T
    subst hT hL ha
    refine ⟨h - 1/8 + h, (h - 1/8)/2, (h, 0), (1/8 + (h-1/8)/2, h),
      (1/8 + (h-1/8)/2, -h), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨0, h, by linarith, Or.inr (Or.inl ⟨by linarith, ?_, ?_⟩)⟩
      · push_cast; ring
      · simp only [move]; ext <;> simp only <;> ring
    · refine ⟨k, h, by linarith, Or.inr (Or.inr (Or.inr ⟨by linarith, ?_, ?_⟩))⟩
      · ring
      · simp only [move]; ext <;> simp only <;> ring
    · simp [hit]
    · refine ⟨0, (h-1/8)/2, by linarith, Or.inl ⟨by linarith, ?_, ?_⟩⟩
      · push_cast; ring
      · simp only [move]; ext <;> simp only <;> ring
    · refine ⟨k, (h-1/8)/2, by linarith, Or.inr (Or.inr (Or.inl ⟨by linarith, ?_, ?_⟩))⟩
      · ring
      · simp only [move]; ext <;> simp only <;> ring
    · rw [hit, if_neg]
      simp only
      nlinarith

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_415015.main :=
  ⟨OMA_H_O.orbit, OMA_H_O.count, fun Ω _ μ _ X P h1 h2 h3 =>
    OMA_H_O.stationary Ω μ X P h1 h2 h3⟩
