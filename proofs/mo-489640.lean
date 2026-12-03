import OMAStatements.S_mo_489640
import Mathlib

namespace W215

noncomputable def a (n : ℕ) : ℝ := -1 + (-1 : ℝ) ^ n / ((n : ℝ) + 2)

noncomputable def g (n : ℕ) (x : ℝ) : ℝ := 1 - 1 / (1 + (n : ℝ) * x ^ 2)

noncomputable def F (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (a n * p.1, g n p.1)

lemma g_zero (n : ℕ) : g n 0 = 0 := by simp [g]

lemma den_pos (n : ℕ) (x : ℝ) : 0 < 1 + (n : ℝ) * x ^ 2 := by positivity

lemma g_cont (n : ℕ) : Continuous (g n) := by
  unfold g
  refine continuous_const.sub (continuous_const.div (by fun_prop) ?_)
  intro x; exact (den_pos n x).ne'

lemma F_smooth (n : ℕ) : ContDiff ℝ ⊤ (F n) := by
  unfold F g
  refine ContDiff.prodMk (contDiff_const.mul contDiff_fst) ?_
  refine contDiff_const.sub (contDiff_const.div (by fun_prop) ?_)
  intro x; exact (den_pos n x.1).ne'

lemma a_even (n : ℕ) : a (2 * n) = -1 + 1 / ((2 * n : ℕ) + 2 : ℝ) := by
  simp [a, pow_mul]

lemma a_odd (n : ℕ) : a (2 * n + 1) = -1 - 1 / ((2 * n + 1 : ℕ) + 2 : ℝ) := by
  simp [a, pow_succ, pow_mul]; ring

lemma a_ne_one (n : ℕ) : a n ≠ 1 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [a_even]
    have : 1 / ((2 * m : ℕ) + 2 : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num); simp
    linarith
  · rw [a_odd]
    have : 0 ≤ 1 / ((2 * m + 1 : ℕ) + 2 : ℝ) := by positivity
    linarith

lemma iter_fst (n k : ℕ) (p : ℝ × ℝ) : ((F n)^[k] p).1 = a n ^ k * p.1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', F]; simp [ih, pow_succ]; ring

lemma iter_snd (n k : ℕ) (p : ℝ × ℝ) : ((F n)^[k + 1] p).2 = g n (a n ^ k * p.1) := by
  rw [Function.iterate_succ_apply', F]; simp [iter_fst]

lemma fixed (n : ℕ) (p : ℝ × ℝ) : F n p = p ↔ p = 0 := by
  constructor
  · intro h
    have h1 : a n * p.1 = p.1 := congrArg Prod.fst h
    have h2 : g n p.1 = p.2 := congrArg Prod.snd h
    have hx : p.1 = 0 := by
      by_contra hx
      exact a_ne_one n (mul_right_cancel₀ hx (by rw [h1, one_mul]))
    rw [hx, g_zero] at h2
    exact Prod.ext hx h2.symm
  · rintro rfl
    simp [F, g_zero]

end W215

open Filter Topology W215 in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨F, fun n => (F_smooth n).of_le le_top, ?_, ?_, ?_, fun n p => fixed n p, ?_, ?_⟩
  · intro p
    unfold OMA.S_mo_489640.limitMap F
    refine Tendsto.prodMk_nhds ?_ ?_
    · have ha : Tendsto a atTop (𝓝 (-1)) := by
        have h0 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          apply squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 2))
          · intro n; simp [norm_div, abs_of_pos (show (0:ℝ) < n + 2 by positivity)]
          · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            have h2 : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
            convert this.comp h2 using 2
            simp; ring
        have := h0.const_add (-1 : ℝ)
        change Tendsto (fun n : ℕ => -1 + (-1 : ℝ) ^ n / ((n : ℝ) + 2)) atTop (𝓝 (-1))
        simpa using this
      simpa using ha.mul_const p.1
    · by_cases hx : p.1 = 0
      · simp [hx, g_zero]
      · simp only [hx, if_false]
        have hd : Tendsto (fun n : ℕ => 1 + (n : ℝ) * p.1 ^ 2) atTop atTop := by
          apply tendsto_atTop_add_const_left
          exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
        have := (tendsto_inv_atTop_zero.comp hd).const_sub (1 : ℝ)
        simpa [g, Function.comp_def] using this
  · intro h
    have hs : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 0) := by
      rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl]
      exact Tendsto.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    have := (continuous_snd.tendsto _).comp ((h.tendsto).comp hs)
    have e : ((fun x : ℝ × ℝ => x.2) ∘ OMA.S_mo_489640.limitMap ∘
        fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) = fun _ => (1 : ℝ) := by
      funext k
      simp [OMA.S_mo_489640.limitMap]
      positivity
    rw [e] at this
    have h0 : (OMA.S_mo_489640.limitMap 0).2 = 0 := by simp [OMA.S_mo_489640.limitMap]
    rw [h0] at this
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)
  · intro p
    unfold OMA.S_mo_489640.limitMap
    constructor
    · intro h
      have h1 : -p.1 = p.1 := congrArg Prod.fst h
      have hx : p.1 = 0 := by linarith
      have h2 := congrArg Prod.snd h
      simp [hx] at h2
      exact Prod.ext hx h2.symm
    · rintro rfl
      simp
  · intro n
    ext p
    simp only [OMA.S_mo_489640.stable, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have habs : |a (2 * n)| < 1 := by
      rw [a_even]
      have h1 : 1 / ((2 * n : ℕ) + 2 : ℝ) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num); simp
      have h2 : 0 < 1 / ((2 * n : ℕ) + 2 : ℝ) := by positivity
      rw [abs_lt]; constructor <;> linarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    rw [← tendsto_add_atTop_iff_nat 1]
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have : Tendsto (fun k : ℕ => a (2 * n) ^ (k + 1) * p.1) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (hpow.comp (tendsto_add_atTop_nat 1)).mul_const p.1
      exact this.congr (fun k => by rw [← Function.iterate_succ_apply, iter_fst])
    · have h3 : Tendsto (fun k : ℕ => a (2 * n) ^ k * p.1) atTop (𝓝 0) := by
        simpa using hpow.mul_const p.1
      have := ((g_cont (2 * n)).tendsto 0).comp h3
      rw [g_zero] at this
      exact this.congr (fun k => by rw [Function.comp_apply, ← Function.iterate_succ_apply, iter_snd])
  · intro n
    ext p
    simp only [OMA.S_mo_489640.stable, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hx
      have h1 := (continuous_fst.tendsto _).comp h
      simp only [Function.comp_def, iter_fst] at h1
      have hge : ∀ k : ℕ, |p.1| ≤ |a (2 * n + 1) ^ k * p.1| := by
        intro k
        rw [abs_mul, abs_pow]
        have : 1 ≤ |a (2 * n + 1)| := by
          rw [a_odd]
          have : 0 ≤ 1 / ((2 * n + 1 : ℕ) + 2 : ℝ) := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        nlinarith [one_le_pow₀ (n := k) this, abs_nonneg p.1]
      have hpos : 0 < |p.1| := abs_pos.mpr hx
      have := (h1.abs).eventually (gt_mem_nhds (show |((0 : ℝ × ℝ)).1| < |p.1| by simpa using hpos))
      obtain ⟨k, hk⟩ := this.exists
      exact absurd (hge k) (not_le.mpr hk)
    · intro hx
      have e : ∀ k, (F (2 * n + 1))^[k] p = (0, if k = 0 then p.2 else 0) := by
        intro k
        cases k with
        | zero => simp [Prod.ext_iff, hx]
        | succ k =>
          ext
          · show ((F (2 * n + 1))^[k + 1] p).1 = 0
            rw [iter_fst, hx, mul_zero]
          · show ((F (2 * n + 1))^[k + 1] p).2 = (if k + 1 = 0 then p.2 else 0)
            rw [iter_snd, hx, mul_zero, g_zero]; simp
      simp_rw [e]
      rw [← tendsto_add_atTop_iff_nat 1]
      simp only [Nat.add_one_ne_zero, if_false]
      exact tendsto_const_nhds
