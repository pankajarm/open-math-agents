import OMAStatements.S_erdos_335_c2
import Mathlib

namespace G2E335

open Filter Topology OMA.S_erdos_335_c2

lemma density_per (m : ℕ) (hm : 0 < m) (R : Finset ℕ) (hR : ∀ x ∈ R, x < m) :
    HasDensity {n | n % m ∈ R} (R.card / m) := by
  classical
  let c : ℕ → ℕ := fun n => ∑ i ∈ Finset.range n, if i % m ∈ R then 1 else 0
  have hc : ∀ n, ({n | n % m ∈ R} ∩ Set.Iio n).ncard = c n := by
    intro n
    have hset : ({n | n % m ∈ R} ∩ Set.Iio n) =
        ↑((Finset.range n).filter (fun i => i % m ∈ R)) := by
      ext i
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  have hcm : c m = R.card := by
    have h1 : (Finset.range m).filter (fun i => i % m ∈ R) = R := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, hiR⟩
        rwa [Nat.mod_eq_of_lt hi] at hiR
      · intro hi
        have := hR i hi
        exact ⟨this, by rwa [Nat.mod_eq_of_lt this]⟩
    simp only [c]
    rw [← Finset.card_filter, h1]
  have hper : ∀ n, c (n + m) = c n + R.card := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_add, hcm]
      simp [c]
    | succ k ih =>
      have e1 : k + 1 + m = (k + m) + 1 := by omega
      have e2 : (k + m) % m = k % m := Nat.add_mod_right k m
      simp only [c] at ih ⊢
      rw [e1, Finset.sum_range_succ, ih, Finset.sum_range_succ, e2]
      ring
  have hq : ∀ q t, c (q * m + t) = q * R.card + c t := by
    intro q t
    induction q with
    | zero => simp
    | succ q ih =>
      have e1 : (q + 1) * m + t = (q * m + t) + m := by ring
      rw [e1, hper, ih]
      ring
  have hct : ∀ t, c t ≤ t := by
    intro t
    calc c t ≤ ∑ _i ∈ Finset.range t, 1 := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs <;> simp
      _ = t := by simp
  have hRm : R.card ≤ m := by
    have : R ⊆ Finset.range m := fun x hx => Finset.mem_range.mpr (hR x hx)
    simpa using Finset.card_le_card this
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have bound : ∀ n : ℕ, 1 ≤ n → ‖(c n : ℝ) / n - R.card / m‖ ≤ (m : ℝ) / n := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdm := Nat.div_add_mod' n m
    set q := n / m
    set t := n % m
    have htm : t < m := Nat.mod_lt n hm
    have hcn : c n = q * R.card + c t := by rw [← hdm, hq]
    have hct' := hct t
    have key : (c n : ℝ) * m - n * R.card = (c t : ℝ) * m - t * R.card := by
      have h1 : (c n : ℝ) = q * R.card + c t := by exact_mod_cast hcn
      have h2 : (n : ℝ) = q * m + t := by exact_mod_cast hdm.symm
      rw [h1, h2]
      ring
    rw [Real.norm_eq_abs, div_sub_div _ _ (ne_of_gt hnR) (ne_of_gt hmR), key, abs_div,
      abs_of_pos (mul_pos hnR hmR), div_le_div_iff₀ (mul_pos hnR hmR) hnR]
    have a1 : (c t : ℝ) ≤ t := by exact_mod_cast hct'
    have a2 : (t : ℝ) < m := by exact_mod_cast htm
    have a3 : (R.card : ℝ) ≤ m := by exact_mod_cast hRm
    have a4 : (0 : ℝ) ≤ c t := by positivity
    have a5 : (0 : ℝ) ≤ t := by positivity
    have a6 : (0 : ℝ) ≤ R.card := by positivity
    have hab : |(c t : ℝ) * m - t * R.card| ≤ m * m := by
      rw [abs_le]
      constructor <;> nlinarith
    nlinarith
  have h0 : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
  have hsq : Tendsto (fun n : ℕ => (c n : ℝ) / n - R.card / m) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ h0
    rw [eventually_atTop]
    exact ⟨1, bound⟩
  have hfin := hsq.add_const ((R.card : ℝ) / m)
  simp only [sub_add_cancel, zero_add] at hfin
  unfold HasDensity
  simp only [hc]
  exact hfin

lemma repr (m x0 y0 n : ℕ) (hx0 : x0 < m) (hy0 : y0 < m) (h : x0 + y0 = n % m) :
    ∃ x, x % m = x0 ∧ ∃ y, y % m = y0 ∧ x + y = n := by
  refine ⟨x0 + m * (n / m), ?_, y0, Nat.mod_eq_of_lt hy0, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0]
  · have e := Nat.mod_add_div n m
    omega

lemma sum_mod (m x y : ℕ) (h : x % m + y % m < m) : (x + y) % m = x % m + y % m := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt h]

lemma sumset1 (m a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ m) :
    Set.image2 (· + ·) (A m a) (B m b) = {n | n % m ∈ Finset.range (a + b)} := by
  ext n
  simp only [Set.mem_image2, A, B, Set.mem_setOf_eq, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    have hy' : y % m ≤ b := by omega
    rw [sum_mod m x y (by omega)]
    omega
  · intro hn
    have hmod := Nat.mod_lt n (show 0 < m by omega)
    have build : ∀ x0 y0, x0 < a → (y0 < b - 1 ∨ y0 = b) → x0 + y0 = n % m →
        ∃ x, x % m < a ∧ ∃ y, (y % m < b - 1 ∨ y % m = b) ∧ x + y = n := by
      intro x0 y0 hx0 hy0 hs
      obtain ⟨x, hx, y, hy, hxy⟩ := repr m x0 y0 n (by omega) (by omega) hs
      exact ⟨x, by omega, y, by rw [hy]; exact hy0, hxy⟩
    by_cases h1 : n % m < a
    · exact build (n % m) 0 h1 (Or.inl (by omega)) (by omega)
    by_cases h2 : n % m ≤ a + b - 3
    · exact build (a - 1) (n % m - (a - 1)) (by omega) (Or.inl (by omega)) (by omega)
    by_cases h3 : n % m = a + b - 2
    · exact build (a - 2) b (by omega) (Or.inr rfl) (by omega)
    · exact build (a - 1) b (by omega) (Or.inr rfl) (by omega)

lemma sumset2 (m a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ m) :
    Set.image2 (· + ·) (A m a) (A m b) = {n | n % m ∈ Finset.range (a + b - 1)} := by
  ext n
  simp only [Set.mem_image2, A, Set.mem_setOf_eq, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [sum_mod m x y (by omega)]
    omega
  · intro hn
    by_cases h1 : n % m < a
    · obtain ⟨x, hx, y, hy, hxy⟩ := repr m (n % m) 0 n (by omega) (by omega) (by omega)
      exact ⟨x, by omega, y, by omega, hxy⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := repr m (a - 1) (n % m - (a - 1)) n (by omega) (by omega)
        (by omega)
      exact ⟨x, by omega, y, by omega, hxy⟩

lemma A_eq (m a : ℕ) : A m a = {n | n % m ∈ Finset.range a} := by
  ext n
  simp [A]

lemma B_eq (m b : ℕ) (hb : 2 ≤ b) : B m b = {n | n % m ∈ insert b (Finset.range (b - 1))} := by
  ext n
  simp only [B, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_range]
  tauto

end G2E335

open G2E335 OMA.S_erdos_335_c2 in
theorem OMA.solution : type_of% @OMA.S_erdos_335_c2.main := by
  intro m a b ha hb hab
  have hm : 0 < m := by omega
  have hrange : ∀ k, k ≤ m → ∀ x ∈ Finset.range k, x < m := by
    intro k hk x hx
    have := Finset.mem_range.mp hx
    omega
  have dA : ∀ k, k ≤ m → OMA.S_erdos_335_c2.HasDensity (A m k) (k / m) := by
    intro k hk
    have := density_per m hm (Finset.range k) (hrange k hk)
    rw [Finset.card_range] at this
    rw [A_eq]
    exact this
  refine ⟨dA a (by omega), ?_, ?_, dA b (by omega), ?_⟩
  · have hnot : b ∉ Finset.range (b - 1) := by simp
    have := density_per m hm (insert b (Finset.range (b - 1))) (by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_range] at hx
      omega)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_range, Nat.sub_add_cancel (by omega)] at this
    rw [B_eq m b hb]
    exact this
  · have := density_per m hm (Finset.range (a + b)) (hrange (a + b) hab)
    rw [Finset.card_range] at this
    rw [sumset1 m a b ha hb hab]
    push_cast at this
    rw [add_div] at this
    exact this
  · have := density_per m hm (Finset.range (a + b - 1)) (hrange (a + b - 1) (by omega))
    rw [Finset.card_range] at this
    rw [sumset2 m a b (by omega) (by omega) hab]
    exact this
