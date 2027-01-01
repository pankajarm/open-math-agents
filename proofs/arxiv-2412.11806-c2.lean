import OMAStatements.S_arxiv_2412_11806_c2
import Mathlib

namespace PopaC
open OMA.S_arxiv_2412_11806_c2 Filter Topology Real

lemma nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (h : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s)
    (h' : ∀ s, 0 ≤ s → 0 ≤ f' s) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
      (fun s hs => (h s hs).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Ici] at hs; exact (h s (le_of_lt hs)).hasDerivWithinAt
    · rw [interior_Ici] at hs; exact h' s (le_of_lt hs)
  rw [← h0]; exact this (Set.mem_Ici.2 le_rfl) hs hs

/-- error term of one step, `s = 1/x` -/
noncomputable def F (s : ℝ) : ℝ := s - log (1 + s) - s ^ 2 * (2 + s) / (4 * (1 + s) ^ 2)

lemma F_deriv {s : ℝ} (hs : 0 ≤ s) : HasDerivAt F ((5 * s ^ 2 + 3 * s ^ 3) / (4 * (1 + s) ^ 3)) s := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have a := (hasDerivAt_id s).sub (((hasDerivAt_id s).const_add 1).log h1)
  have b := (((hasDerivAt_id s).pow 2).mul ((hasDerivAt_id s).const_add 2)).div
    ((((hasDerivAt_id s).const_add 1).pow 2).const_mul 4) (by simpa using h1)
  refine (a.sub b).congr_deriv ?_
  simp
  field_simp
  ring

lemma F_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ F s :=
  nonneg_of_deriv (by simp [F]) (fun _ h => F_deriv h) (fun s h => by positivity) hs

lemma F_le {s : ℝ} (hs : 0 ≤ s) : F s ≤ 5 / 12 * s ^ 3 := by
  have := nonneg_of_deriv (f := fun s => 5 / 12 * s ^ 3 - F s)
    (f' := fun s => 5 / 4 * s ^ 2 - (5 * s ^ 2 + 3 * s ^ 3) / (4 * (1 + s) ^ 3)) (by simp [F])
    (fun s h => (((hasDerivAt_pow 3 s).const_mul (5 / 12)).sub (F_deriv h)).congr_deriv (by push_cast; ring))
    (fun s h => by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      have : 0 ≤ s ^ 2 * (12 * s + 15 * s ^ 2 + 5 * s ^ 3) := by positivity
      nlinarith) hs
  linarith

lemma x_pos (k : ℕ) : 0 < x k := by
  induction k with
  | zero => simp [x]
  | succ k ih => rw [x]; positivity

lemma x_succ (k : ℕ) : x (k + 1) = x k + 2 + 1 / x k := by
  have := (x_pos k).ne'
  rw [x]; field_simp; ring

lemma x_ge (k : ℕ) : 2 * (k : ℝ) + 1 ≤ x k := by
  induction k with
  | zero => simp [x]
  | succ k ih =>
    rw [x_succ]; push_cast
    have : 0 < 1 / x k := one_div_pos.2 (x_pos k)
    linarith

lemma x_le (k : ℕ) : x k ≤ 2 * (k : ℝ) + 1 + √k := by
  induction k with
  | zero => simp [x]
  | succ k ih =>
    rw [x_succ]; push_cast
    have h1 : 1 / x k ≤ √((k : ℝ) + 1) - √k := by
      have a := x_ge k
      have b : (√((k : ℝ) + 1)) ^ 2 = k + 1 := sq_sqrt (by positivity)
      have c : (√(k : ℝ)) ^ 2 = k := sq_sqrt (by positivity)
      have ha := sqrt_nonneg ((k : ℝ) + 1); have hc := sqrt_nonneg (k : ℝ)
      have hsum : √((k : ℝ) + 1) + √k ≤ 2 * k + 1 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
          refine le_of_sq_le_sq ?_ (by positivity)
          nlinarith [sq_nonneg (√((k : ℝ) + 1) - √k)]
      have e : (√((k : ℝ) + 1) - √k) * (√((k : ℝ) + 1) + √k) = 1 := by nlinarith
      have hpos : 0 < √((k : ℝ) + 1) + √k := by
        have := sqrt_pos.2 (by positivity : (0 : ℝ) < k + 1); linarith
      rw [div_le_iff₀ (x_pos k)]
      have : 0 ≤ √((k : ℝ) + 1) - √k := sub_nonneg.2 (sqrt_le_sqrt (by linarith))
      refine e.symm.le.trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith) this
    linarith

lemma step (k : ℕ) : approx (k + 1) - approx k = F (1 / x k) := by
  have h := x_pos k
  have h1 := x_pos (k + 1)
  have e : x (k + 1) = x k * (1 + 1 / x k) ^ 2 := rfl
  have l : log (x (k + 1) / 2) = log (x k / 2) + 2 * log (1 + 1 / x k) := by
    have : x (k + 1) / 2 = x k / 2 * (1 + 1 / x k) ^ 2 := by rw [e]; ring
    rw [this, log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
  unfold approx F
  rw [l, e]; push_cast
  field_simp
  ring

lemma mono (k : ℕ) : approx k ≤ approx (k + 1) := by
  have := F_nonneg (one_div_pos.2 (x_pos k)).le
  have := step k; linarith

lemma x_four {k : ℕ} (hk : 1 ≤ k) : 4 ≤ x k := by
  induction k, hk using Nat.le_induction with
  | base => rw [x_succ]; norm_num [x]
  | succ k _ ih => rw [x_succ]; have : 0 < 1 / x k := one_div_pos.2 (x_pos k); linarith

lemma anti {k : ℕ} (hk : 1 ≤ k) : approx (k + 1) + 1 / (4 * x (k + 1) ^ 2) ≤ approx k + 1 / (4 * x k ^ 2) := by
  have h4 := x_four hk
  have h := x_pos k
  have a := F_le (one_div_pos.2 h).le
  have b := step k
  have c : 5 / 12 * (1 / x k) ^ 3 ≤ 1 / (4 * x k ^ 2) - 1 / (4 * x (k + 1) ^ 2) := by
    have e : x (k + 1) = x k * (1 + 1 / x k) ^ 2 := rfl
    rw [e]
    generalize x k = y at *
    have e2 : 1 / (4 * y ^ 2) - 1 / (4 * (y * (1 + 1 / y) ^ 2) ^ 2) - 5 / 12 * (1 / y) ^ 3
        = (3 * y * ((y + 1) ^ 4 - y ^ 4) - 5 * (y + 1) ^ 4) / (12 * y ^ 3 * (y + 1) ^ 4) := by
      field_simp; ring
    have e3 : 0 ≤ 3 * y * ((y + 1) ^ 4 - y ^ 4) - 5 * (y + 1) ^ 4 := by
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 4 := ⟨y - 4, by ring⟩
      have hz : 0 ≤ z := by linarith
      ring_nf; positivity
    have : 0 ≤ (3 * y * ((y + 1) ^ 4 - y ^ 4) - 5 * (y + 1) ^ 4) / (12 * y ^ 3 * (y + 1) ^ 4) := by positivity
    linarith
  linarith

lemma exists_C : ∃ C, Tendsto approx atTop (𝓝 C) ∧ ∀ n, 1 ≤ n → approx n ≤ C ∧ C ≤ approx n + 1 / (4 * x n ^ 2) := by
  have hm : Monotone approx := monotone_nat_of_le_succ mono
  have hU : ∀ n, 1 ≤ n → ∀ m, n ≤ m → approx m + 1 / (4 * x m ^ 2) ≤ approx n + 1 / (4 * x n ^ 2) := by
    intro n hn m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (anti (by omega)).trans ih
  have hb : ∀ n, 1 ≤ n → ∀ m, approx m ≤ approx n + 1 / (4 * x n ^ 2) := by
    intro n hn m
    have h1 := hU n hn (max n m) (le_max_left _ _)
    have h2 := hm (le_max_right n m)
    have h3 : 0 ≤ 1 / (4 * x (max n m) ^ 2) := by positivity
    linarith
  have hB : BddAbove (Set.range approx) := ⟨_, by rintro _ ⟨m, rfl⟩; exact hb 1 le_rfl m⟩
  exact ⟨_, tendsto_atTop_ciSup hm hB, fun n hn => ⟨le_ciSup hB n, ciSup_le (hb n hn)⟩⟩

lemma ratio : Tendsto (fun k : ℕ => x k / (2 * k)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => 1 + (1 / (k : ℝ) + 1 / √k)) atTop (𝓝 1) := by
    have a := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have b : Tendsto (fun k : ℕ => 1 / √(k : ℝ)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact this.congr fun k => by simp
    simpa using (a.add b).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ (by positivity)]; linarith [x_ge k]
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    have hs := sqrt_pos.2 hk
    have e : 1 / √(k : ℝ) * k = √k := by
      have := sq_sqrt hk.le; field_simp; linarith
    have e2 : (1 + (1 / (k : ℝ) + 1 / √k)) * (2 * k) = 2 * k + 2 + 2 * (1 / √(k : ℝ) * k) := by field_simp; ring
    rw [e2, e]; linarith [x_le k]

lemma x_top : Tendsto x atTop atTop := by
  refine tendsto_atTop_mono (fun k => (by linarith [x_ge k] : (k : ℝ) ≤ x k)) tendsto_natCast_atTop_atTop
  
lemma lim {C : ℝ} (h : Tendsto approx atTop (𝓝 C)) :
    Tendsto (fun k : ℕ => x k - (2 * k + log k / 2)) atTop (𝓝 C) := by
  have h1 : Tendsto (fun k : ℕ => log (x k / (2 * k))) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp ratio
    rw [log_one] at this; exact this
  have h2 : Tendsto (fun k : ℕ => 1 / (4 * x k)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp x_top).const_mul (1 / 4)
    simp only [mul_zero] at this
    refine this.congr fun k => ?_
    simp; ring
  have h3 := (h.add (h1.div_const 2)).sub h2
  simp only [zero_div, add_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := x_pos k
  have e : log (x k / (2 * k)) = log (x k / 2) - log k := by
    rw [← log_div (by positivity) hk.ne', div_div]
  rw [e, approx]; ring

lemma x3 : x 3 = 8.41 := by
  rw [x_succ, x_succ, x_succ]; norm_num [x]

end PopaC

open PopaC in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_11806_c2.main := by
  obtain ⟨C, hC, hb⟩ := exists_C
  refine ⟨C, lim hC, fun n hn => ⟨?_, ?_, ?_⟩, ?_⟩
  · linarith [(hb n hn).1]
  · linarith [(hb n hn).2]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := x_ge n
    have h2 : (2 * (n : ℝ)) ^ 2 ≤ OMA.S_arxiv_2412_11806_c2.x n ^ 2 := by gcongr; linarith
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · obtain ⟨h1, h2⟩ := hb 3 (by norm_num)
    have e : Real.log (8.41 / 2) = 2 * Real.log 2 + Real.log 1.05125 := by
      rw [show (8.41 / 2 : ℝ) = 2 ^ 2 * 1.05125 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have l1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.05125 by norm_num)
    have l2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.05125 by norm_num)
    have l3 := Real.log_two_gt_d9
    have l4 := Real.log_two_lt_d9
    rw [OMA.S_arxiv_2412_11806_c2.approx, x3, e] at h1 h2
    norm_num at h1 h2 l1 l2 l3 l4 ⊢
    constructor <;> linarith
