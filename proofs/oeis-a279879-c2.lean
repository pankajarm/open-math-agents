import OMAStatements.S_oeis_a279879_c2
import Mathlib

namespace P5A279879

open OMA.S_oeis_a279879_c2 PowerSeries

/-! The local rule -/

theorem next_off : ∀ l r u d : Bool, (l = false ∨ r = false ∨ u = false ∨ d = false) →
    next false (l.toNat + r.toNat + u.toNat + d.toNat) = true := by decide

theorem next_on_pair : ∀ t : Bool,
    next true (true.toNat + true.toNat + t.toNat + t.toNat) = false := by decide

theorem stage_succ (n : ℕ) (x y : ℤ) : stage (n + 1) x y =
    next (stage n x y) ((stage n (x - 1) y).toNat + (stage n (x + 1) y).toNat +
      (stage n x (y - 1)).toNat + (stage n x (y + 1)).toNat) := rfl

/-! Symmetry in the x-axis -/

theorem sym : ∀ (n : ℕ) (x y : ℤ), stage n x (-y) = stage n x y
  | 0, x, y => by simp [stage]
  | n + 1, x, y => by
      have h1 : stage n x (-y - 1) = stage n x (y + 1) := by
        rw [← sym n x (y + 1)]; congr 1; ring
      have h2 : stage n x (-y + 1) = stage n x (y - 1) := by
        rw [← sym n x (y - 1)]; congr 1; ring
      rw [stage_succ, stage_succ, sym n x y, sym n (x - 1) y, sym n (x + 1) y, h1, h2]
      congr 1
      omega

/-! Confinement to the diamond -/

theorem conf_step1 (k m : ℕ) (H : ∀ x y : ℤ, m < x.natAbs + y.natAbs → stage k x y = false) :
    ∀ x y : ℤ, m < x.natAbs + y.natAbs → stage (k + 1) x y = true := by
  intro x y h
  rw [stage_succ, H x y h]
  apply next_off
  rcases le_or_gt 0 x with hx | hx
  · exact Or.inr (Or.inl (H (x + 1) y (by omega)))
  · exact Or.inl (H (x - 1) y (by omega))

theorem conf_step2 (k m : ℕ) (H : ∀ x y : ℤ, m < x.natAbs + y.natAbs → stage k x y = true) :
    ∀ x y : ℤ, m + 1 < x.natAbs + y.natAbs → stage (k + 1) x y = false := by
  intro x y h
  rw [stage_succ, H x y (by omega), H (x - 1) y (by omega), H (x + 1) y (by omega),
    H x (y - 1) (by omega), H x (y + 1) (by omega)]
  decide

theorem conf : ∀ m : ℕ,
    (∀ x y : ℤ, m < x.natAbs + y.natAbs → stage (2 * m) x y = false) ∧
    (∀ x y : ℤ, m < x.natAbs + y.natAbs → stage (2 * m + 1) x y = true)
  | 0 => by
      have h0 : ∀ x y : ℤ, 0 < x.natAbs + y.natAbs → stage (2 * 0) x y = false := by
        intro x y h
        show decide (x = 0 ∧ y = 0) = false
        rw [decide_eq_false_iff_not]
        omega
      exact ⟨h0, conf_step1 (2 * 0) 0 h0⟩
  | m + 1 => by
      have h0 : ∀ x y : ℤ, m + 1 < x.natAbs + y.natAbs → stage (2 * (m + 1)) x y = false :=
        conf_step2 (2 * m + 1) m (conf m).2
      exact ⟨h0, conf_step1 (2 * (m + 1)) (m + 1) h0⟩

/-! The x-axis inside the diamond -/

theorem even_of_odd (m : ℕ) (hm : 1 ≤ m)
    (hO : ∀ x : ℤ, x.natAbs ≤ m → stage (2 * m + 1) x 0 = false) :
    ∀ x : ℤ, x.natAbs ≤ m + 1 → stage (2 * (m + 1)) x 0 = true := by
  intro x hx
  have c1 := (conf m).2
  show stage (2 * m + 1 + 1) x 0 = true
  rw [stage_succ]
  by_cases h : x.natAbs ≤ m
  · rw [hO x h]
    apply next_off
    rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
    · exact Or.inr (Or.inl (hO (x + 1) (by omega)))
    · exact Or.inr (Or.inl (hO (x + 1) (by omega)))
    · exact Or.inl (hO (x - 1) (by omega))
  · have hc : stage (2 * m + 1) x 0 = true := c1 x 0 (by omega)
    have hu : stage (2 * m + 1) x (0 + 1) = true := c1 x (0 + 1) (by omega)
    have hd : stage (2 * m + 1) x (0 - 1) = true := c1 x (0 - 1) (by omega)
    rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with hx0 | hx0
    · rw [hc, hu, hd, c1 (x - 1) 0 (by omega), hO (x + 1) (by omega)]
      decide
    · rw [hc, hu, hd, hO (x - 1) (by omega), c1 (x + 1) 0 (by omega)]
      decide

theorem odd_of_even (M : ℕ) (hM : 1 ≤ M)
    (hE : ∀ x : ℤ, x.natAbs ≤ M → stage (2 * M) x 0 = true) :
    ∀ x : ℤ, x.natAbs ≤ M → stage (2 * M + 1) x 0 = false := by
  intro x hx
  have c0 := (conf M).1
  rw [stage_succ, hE x hx]
  by_cases h : x.natAbs < M
  · have hs : stage (2 * M) x (0 - 1) = stage (2 * M) x (0 + 1) := by
      have h' := sym (2 * M) x (0 + 1)
      have e : (-(0 + 1) : ℤ) = 0 - 1 := by norm_num
      rw [e] at h'
      exact h'
    rw [hE (x - 1) (by omega), hE (x + 1) (by omega), hs]
    exact next_on_pair _
  · have hu : stage (2 * M) x (0 + 1) = false := c0 x (0 + 1) (by omega)
    have hd : stage (2 * M) x (0 - 1) = false := c0 x (0 - 1) (by omega)
    rcases lt_or_gt_of_ne (show x ≠ 0 by omega) with hx0 | hx0
    · rw [hu, hd, c0 (x - 1) 0 (by omega), hE (x + 1) (by omega)]
      decide
    · rw [hu, hd, hE (x - 1) (by omega), c0 (x + 1) 0 (by omega)]
      decide

theorem odd_axis : ∀ m : ℕ, ∀ x : ℤ, x.natAbs ≤ m + 1 → stage (2 * (m + 1) + 1) x 0 = false
  | 0 => by
      intro x hx
      have h : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      rcases h with rfl | rfl | rfl <;> decide
  | m + 1 => odd_of_even (m + 1 + 1) (by omega) (even_of_odd (m + 1) (by omega) (odd_axis m))

theorem even_axis (M : ℕ) (hM : 2 ≤ M) :
    ∀ x : ℤ, x.natAbs ≤ M → stage (2 * M) x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 + 1 := ⟨M - 2, by omega⟩
  exact even_of_odd (k + 1) (by omega) (odd_axis k)

theorem odd_axis_all : ∀ m : ℕ, ∀ x : ℤ, x.natAbs ≤ m → stage (2 * m + 1) x 0 = false
  | 0 => by
      intro x hx
      have h : x = 0 := by omega
      subst h
      decide
  | m + 1 => odd_axis m

/-! The values of the sequence -/

theorem geom2 (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_low (f : ℕ → ℕ) (M : ℕ) (hf : ∀ j, j ≤ M → f j = 2 ^ j) (hg : ∀ j, M < j → f j = 0) :
    ∀ N, M ≤ N → ∑ j ∈ Finset.range (N + 1), f j + 1 = 2 ^ (M + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (fun j hj => hf j (by rw [Finset.mem_range] at hj; omega))]
    exact geom2 (M + 1)
  | succ N hN ih =>
    rw [Finset.sum_range_succ, hg (N + 1) (by omega)]
    exact ih

theorem sum_high (f : ℕ → ℕ) (M : ℕ) (hf : ∀ j, j ≤ M → f j = 0) (hg : ∀ j, M < j → f j = 2 ^ j) :
    ∀ N, M ≤ N → ∑ j ∈ Finset.range (N + 1), f j + 2 ^ (M + 1) = 2 ^ (N + 1) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero (fun j hj => hf j (by rw [Finset.mem_range] at hj; omega))]
    simp
  | succ N hN ih =>
    rw [Finset.sum_range_succ, hg (N + 1) (by omega), pow_succ 2 (N + 1)]
    omega

theorem a_even (M : ℕ) (hM : 2 ≤ M) : a (2 * M) + 1 = 2 ^ (M + 1) := by
  have c0 := (conf M).1
  have hE := even_axis M hM
  have hf : ∀ j : ℕ, j ≤ M → (stage (2 * M) (-(j : ℤ)) 0).toNat * 2 ^ j = 2 ^ j := fun j hj => by
    rw [hE (-(j : ℤ)) (by omega)]; simp
  have hg : ∀ j : ℕ, M < j → (stage (2 * M) (-(j : ℤ)) 0).toNat * 2 ^ j = 0 := fun j hj => by
    rw [c0 (-(j : ℤ)) 0 (by omega)]; simp
  exact sum_low (fun j => (stage (2 * M) (-(j : ℤ)) 0).toNat * 2 ^ j) M hf hg (2 * M) (by omega)

theorem a_odd (M : ℕ) : a (2 * M + 1) + 2 ^ (M + 1) = 2 ^ (2 * M + 1 + 1) := by
  have c1 := (conf M).2
  have hO := odd_axis_all M
  have hf : ∀ j : ℕ, j ≤ M → (stage (2 * M + 1) (-(j : ℤ)) 0).toNat * 2 ^ j = 0 := fun j hj => by
    rw [hO (-(j : ℤ)) (by omega)]; simp
  have hg : ∀ j : ℕ, M < j → (stage (2 * M + 1) (-(j : ℤ)) 0).toNat * 2 ^ j = 2 ^ j :=
    fun j hj => by
      rw [c1 (-(j : ℤ)) 0 (by omega)]; simp
  exact sum_high (fun j => (stage (2 * M + 1) (-(j : ℤ)) 0).toNat * 2 ^ j) M hf hg (2 * M + 1)
    (by omega)

theorem rec9 (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℤ) = 7 * (a (n - 2) : ℤ) - 14 * (a (n - 4) : ℤ) + 8 * (a (n - 6) : ℤ) := by
  obtain ⟨M, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨K, rfl⟩ : ∃ K, M = K + 3 := ⟨M - 3, by omega⟩
    have e1 : 2 * (K + 3) - 2 = 2 * (K + 2) := by omega
    have e2 : 2 * (K + 3) - 4 = 2 * (K + 1) := by omega
    have e3 : 2 * (K + 3) - 6 = 2 * K := by omega
    rw [e1, e2, e3]
    have h3 := a_even (K + 3) (by omega)
    have h2 := a_even (K + 2) (by omega)
    have h1 := a_even (K + 1) (by omega)
    have h0 := a_even K (by omega)
    zify at h0 h1 h2 h3
    linear_combination h3 - 7 * h2 + 14 * h1 - 8 * h0
  · obtain ⟨K, rfl⟩ : ∃ K, M = K + 3 := ⟨M - 3, by omega⟩
    have e1 : 2 * (K + 3) + 1 - 2 = 2 * (K + 2) + 1 := by omega
    have e2 : 2 * (K + 3) + 1 - 4 = 2 * (K + 1) + 1 := by omega
    have e3 : 2 * (K + 3) + 1 - 6 = 2 * K + 1 := by omega
    rw [e1, e2, e3]
    have h3 := a_odd (K + 3)
    have h2 := a_odd (K + 2)
    have h1 := a_odd (K + 1)
    have h0 := a_odd K
    zify at h0 h1 h2 h3
    linear_combination h3 - 7 * h2 + 14 * h1 - 8 * h0

/-! The generating function -/

theorem gf_of_rec (f : ℕ → ℤ) (h0 : f 0 = 1) (h1 : f 1 = 2) (h2 : f 2 = 2) (h3 : f 3 = 12)
    (h4 : f 4 = 7) (h5 : f 5 = 56) (h6 : f 6 = 15) (h7 : f 7 = 240) (h8 : f 8 = 31)
    (hrec : ∀ n, 9 ≤ n → f n = 7 * f (n - 2) - 14 * f (n - 4) + 8 * f (n - 6)) :
    PowerSeries.mk f * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 := by
  have hD : PowerSeries.mk f * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      PowerSeries.mk f - C (7 : ℤ) * (PowerSeries.mk f * X ^ 2) + C (14 : ℤ) * (PowerSeries.mk f * X ^ 4)
        - C (8 : ℤ) * (PowerSeries.mk f * X ^ 6) := by
    simp only [map_ofNat]
    ring
  have hN : (1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 : ℤ⟦X⟧) =
      1 + C (2 : ℤ) * X ^ 1 - C (5 : ℤ) * X ^ 2 - C (2 : ℤ) * X ^ 3 + C (7 : ℤ) * X ^ 4
        - C (14 : ℤ) * X ^ 6 + C (8 : ℤ) * X ^ 8 := by
    simp only [map_ofNat]
    ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk]
  by_cases hn : 9 ≤ n
  · have e2 : 2 ≤ n := by omega
    have e4 : 4 ≤ n := by omega
    have e6 : 6 ≤ n := by omega
    have n0 : ¬ n = 0 := by omega
    have n1 : ¬ n = 1 := by omega
    have n2 : ¬ n = 2 := by omega
    have n3 : ¬ n = 3 := by omega
    have n4 : ¬ n = 4 := by omega
    have n6 : ¬ n = 6 := by omega
    have n8 : ¬ n = 8 := by omega
    rw [if_pos e2, if_pos e4, if_pos e6, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4,
      if_neg n6, if_neg n8, hrec n hn]
    ring
  · have hn' : n < 9 := by omega
    interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]

end P5A279879

open OMA.S_oeis_a279879_c2 P5A279879

theorem OMA.solution : type_of% @OMA.S_oeis_a279879_c2.main := by
  have v0 : a 0 = 1 := by decide
  have v2 : a 2 = 2 := by decide
  have v1 : a 1 = 2 := by
    have h := a_odd 0
    norm_num at h
    omega
  have v3 : a 3 = 12 := by
    have h := a_odd 1
    norm_num at h
    omega
  have v4 : a 4 = 7 := by
    have h := a_even 2 (by omega)
    norm_num at h
    omega
  have v5 : a 5 = 56 := by
    have h := a_odd 2
    norm_num at h
    omega
  have v6 : a 6 = 15 := by
    have h := a_even 3 (by omega)
    norm_num at h
    omega
  have v7 : a 7 = 240 := by
    have h := a_odd 3
    norm_num at h
    omega
  have v8 : a 8 = 31 := by
    have h := a_even 4 (by omega)
    norm_num at h
    omega
  refine ⟨gf_of_rec (fun n => (a n : ℤ)) (by simp [v0]) (by simp [v1]) (by simp [v2])
    (by simp [v3]) (by simp [v4]) (by simp [v5]) (by simp [v6]) (by simp [v7]) (by simp [v8])
    rec9, ?_⟩
  intro n hn
  have h : n = 7 ∨ n = 8 ∨ 9 ≤ n := by omega
  rcases h with rfl | rfl | h9
  · simp [v7, v5, v3, v1]
  · simp [v8, v6, v4, v2]
  · exact ⟨fun _ => by omega, fun _ => rec9 n h9⟩
