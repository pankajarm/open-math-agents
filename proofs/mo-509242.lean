import OMAStatements.S_mo_509242
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter

theorem x207_big_real (e K : ℝ) (he : 0 < e) : ∃ l : ℝ, 1 ≤ l ∧ K < l ^ e := by
  have h1 : Tendsto (fun l : ℝ => l ^ e) atTop atTop := tendsto_rpow_atTop he
  have h2 := (h1.eventually (eventually_gt_atTop K)).and (eventually_ge_atTop (1 : ℝ))
  obtain ⟨l, hl1, hl2⟩ := h2.exists
  exact ⟨l, hl2, hl1⟩

theorem x207_big_nat (e K : ℝ) (he : 0 < e) : ∃ n : ℕ, 1 ≤ n ∧ K < (n : ℝ) ^ e := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h2 := (h1.eventually (eventually_gt_atTop K)).and (eventually_ge_atTop (1 : ℕ))
  obtain ⟨n, hn1, hn2⟩ := h2.exists
  exact ⟨n, hn2, hn1⟩

theorem x207_cmp (a b A B C l : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hl : 0 < l)
    (h : B * l ^ a ≤ C * (A * l ^ b)) : B * l ^ (a - b) ≤ C * A := by
  have hlb : 0 < l ^ b := Real.rpow_pos_of_pos hl b
  have e : l ^ a = l ^ (a - b) * l ^ b := by
    rw [← Real.rpow_add hl]; ring_nf
  rw [e] at h
  have : (B * l ^ (a - b)) * l ^ b ≤ (C * A) * l ^ b := by nlinarith
  exact le_of_mul_le_mul_right this hlb

theorem x207_part1 (a b A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : ∀ l : ℝ, 1 ≤ l → B * l ^ a ≤ C * (A * l ^ b)) : a ≤ b := by
  by_contra hab
  push Not at hab
  obtain ⟨l, hl1, hl2⟩ := x207_big_real (a - b) (C * A / B) (by linarith)
  have := x207_cmp a b A B C l hA hB hC (by linarith) (h l hl1)
  rw [div_lt_iff₀ hB] at hl2
  nlinarith

theorem x207_part3 (a b A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (h : ∀ N : ℕ, 1 ≤ N → B * (N : ℝ) ^ a ≤ C * (A * (N : ℝ) ^ b)) : a ≤ b := by
  by_contra hab
  push Not at hab
  obtain ⟨n, hn1, hn2⟩ := x207_big_nat (a - b) (C * A / B) (by linarith)
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have := x207_cmp a b A B C n hA hB hC hn (h n hn1)
  rw [div_lt_iff₀ hB] at hn2
  nlinarith

theorem x207_pointwise {X : Type} {N : ℕ} (r : ℝ) (hr : 0 < r) (f : Fin N → X → ℝ)
    (hd : ∀ i j : Fin N, i ≠ j → Disjoint (Function.support (f i)) (Function.support (f j)))
    (x : X) : |∑ i : Fin N, f i x| ^ r = ∑ i : Fin N, |f i x| ^ r := by
  by_cases hex : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := hex
    have hz : ∀ j, j ≠ i → f j x = 0 := by
      intro j hj
      by_contra hne
      have := Set.disjoint_left.mp (hd i j (Ne.symm hj)) (show x ∈ Function.support (f i) from hi)
      exact this hne
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp),
      Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj]; simp [Real.zero_rpow hr.ne']) (by simp)]
  · push Not at hex
    simp [hex, Real.zero_rpow hr.ne']

theorem x207_part2 (X : Type) [MeasurableSpace X] (μ : Measure X) (N : ℕ) (r I : ℝ)
    (f : Fin N → X → ℝ) (hr : 0 < r) (hI : 0 ≤ I)
    (hd : ∀ i j : Fin N, i ≠ j → Disjoint (Function.support (f i)) (Function.support (f j)))
    (hint : ∀ i : Fin N, Integrable (fun x => |f i x| ^ r) μ)
    (hval : ∀ i : Fin N, ∫ x, |f i x| ^ r ∂μ = I) :
    (∫ x, |∑ i : Fin N, f i x| ^ r ∂μ) ^ (1 / r) = (N : ℝ) ^ (1 / r) * I ^ (1 / r) := by
  have e1 : (fun x => |∑ i : Fin N, f i x| ^ r) = fun x => ∑ i : Fin N, |f i x| ^ r :=
    funext (x207_pointwise r hr f hd)
  rw [e1, integral_finsetSum _ (fun i _ => hint i)]
  simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact Real.mul_rpow (Nat.cast_nonneg N) hI

theorem OMA.solution : type_of% @OMA.S_mo_509242.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d s t p q A B C hA hB hC h
    exact x207_part1 _ _ A B C hA hB hC h
  · intro X _ μ N r I f hr hI hd hint hval
    exact x207_part2 X μ N r I f hr hI hd hint hval
  · intro p q A B C hp hq hA hB hC h
    have := x207_part3 _ _ A B C hA hB hC h
    rw [div_le_div_iff₀ hq hp] at this
    linarith
  · intro d s t p q hp hpq h
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (d : ℝ) / q ≤ d / p := div_le_div_of_nonneg_left hd hp hpq
    linarith
