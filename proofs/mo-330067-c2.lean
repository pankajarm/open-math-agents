import OMAStatements.S_mo_330067_c2
import Mathlib

open Filter Topology OMA.S_mo_330067_c2

namespace ZetaErr

lemma floor_eq (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (h1 : (N : ℝ) - 1 < x) (h2 : x < N) : ⌊x⌋₊ = N - 1 := by
  have h3 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by push_cast [hN]; ring
  rw [Nat.floor_eq_iff (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
                           linarith)]
  constructor <;> rw [h3] <;> linarith

/-- The value of the error at the left limit `x → N`. -/
noncomputable def lim (N : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s - (N : ℂ) ^ (1 - s) / (s - 1)

lemma lim_bound (N : ℕ) (hN : 1 ≤ N) (c s : ℝ)
    (h : ∀ x : ℝ, (N : ℝ) - 1 < x → x < N → ‖err s x‖ ≤ c / x ^ s) :
    ‖lim N s‖ ≤ c / (N : ℝ) ^ s := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have t1 : Tendsto (fun x : ℝ => ‖riemannZeta (s : ℂ) - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ (s : ℂ)
      - (x : ℂ) ^ (1 - (s : ℂ)) / ((s : ℂ) - 1)‖) (𝓝[<] (N : ℝ)) (𝓝 ‖lim N s‖) := by
    have : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (1 - (s : ℂ))) (N : ℝ) :=
      (continuousAt_cpow_const (Or.inl (by simpa using hN0))).comp
        (f := fun x : ℝ => (x : ℂ)) Complex.continuous_ofReal.continuousAt
    have h2 : Tendsto _ _ _ := ((this.tendsto.div_const ((s : ℂ) - 1)).const_sub
      (riemannZeta (s : ℂ) - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ (s : ℂ))).norm
    simpa [lim] using h2.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun x : ℝ => c / x ^ s) (𝓝[<] (N : ℝ)) (𝓝 (c / (N : ℝ) ^ s)) := by
    have : ContinuousAt (fun x : ℝ => c / x ^ s) (N : ℝ) :=
      continuousAt_const.div (Real.continuousAt_rpow_const _ _ (Or.inl hN0.ne'))
        (Real.rpow_pos_of_pos hN0 s).ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  have : Set.Ioo ((N : ℝ) - 1) N ∈ 𝓝[<] (N : ℝ) := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [this] with x hx
  have := h x hx.1 hx.2
  rwa [err, floor_eq N hN x hx.1 hx.2] at this

lemma tendsto_pow (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun s : ℂ => ((N : ℂ) ^ (1 - s) - 1) / (s - 1)) (𝓝[≠] 1) (𝓝 (-Complex.log N)) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h : HasDerivAt (fun s : ℂ => (N : ℂ) ^ (1 - s)) (-Complex.log N) 1 := by
    have := ((hasDerivAt_id (1 : ℂ)).const_sub 1).const_cpow (c := (N : ℂ)) (Or.inl hN0)
    simpa using this
  have := h.tendsto_slope
  refine this.congr (fun s => ?_)
  simp [slope_def_field]

lemma tendsto_lim (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (lim N) (𝓝[≠] 1)
      (𝓝 ((Real.eulerMascheroniConstant : ℂ) - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) + Complex.log N)) := by
  have h1 := tendsto_riemannZeta_sub_one_div
  have h2 := tendsto_pow N hN
  have h3 : Tendsto (fun s : ℂ => ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) ^ s) (𝓝[≠] 1)
      (𝓝 (∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ))) := by
    refine tendsto_finsetSum _ (fun n hn => ?_)
    have hn0 : (n : ℂ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      exact_mod_cast (by omega : n ≠ 0)
    have : ContinuousAt (fun s : ℂ => 1 / (n : ℂ) ^ s) 1 :=
      continuousAt_const.div (continuousAt_const_cpow hn0) (by simpa using hn0)
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
  have h4 := (h1.sub h3).sub h2
  rw [sub_neg_eq_add] at h4
  refine h4.congr (fun s => ?_)
  simp only [lim]
  ring

lemma tendsto_real : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[<] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : s ≠ 1 := ne_of_lt hs
    simpa using this

lemma first (N : ℕ) (c : ℝ) (hN : 1 ≤ N)
    (h : ∀ s x : ℝ, 0 < s → s < 1 → (N : ℝ) - 1 < x → x < N → ‖err s x‖ ≤ c / x ^ s) :
    (N : ℝ) * (Real.eulerMascheroniConstant + Real.log N - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℝ)) ≤ c := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have t1 := ((tendsto_lim N hN).comp tendsto_real).norm
  have t2 : Tendsto (fun s : ℝ => c / (N : ℝ) ^ s) (𝓝[<] 1) (𝓝 (c / N)) := by
    have : ContinuousAt (fun s : ℝ => c / (N : ℝ) ^ s) 1 :=
      continuousAt_const.div (Real.continuousAt_const_rpow hN0.ne') (Real.rpow_pos_of_pos hN0 1).ne'
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have key := le_of_tendsto_of_tendsto t1 t2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact lim_bound N hN c s (fun x h1 h2 => h s x hs.1 hs.2 h1 h2))
  have e : (Real.eulerMascheroniConstant : ℂ) - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℂ) + Complex.log N
      = ((Real.eulerMascheroniConstant + Real.log N - ∑ n ∈ Finset.Icc 1 (N - 1), 1 / (n : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real] at key
  have := (le_abs_self _).trans key
  rw [le_div_iff₀ hN0] at this
  linarith

lemma gamma_lower : 0.5607 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 31
  have h2 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_lt_d9
  have h4 : ((harmonic 31 : ℚ) : ℝ) > 4.027 := by
    have : (harmonic 31 : ℚ) > 4.027 := by
      simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have h5 : ((4.027 : ℚ) : ℝ) < ((harmonic 31 : ℚ) : ℝ) := by exact_mod_cast this
    norm_num at h5 ⊢
  rw [Real.eulerMascheroniSeq] at h
  norm_num at h h4 ⊢
  rw [h2] at h
  linarith

lemma restrict (X c : ℝ) (N : ℕ) (hX : X ≤ (N : ℝ) - 1) (h0 : 0 ≤ X) (h : Admissible X c) :
    ∀ s x : ℝ, 0 < s → s < 1 → (N : ℝ) - 1 < x → x < N → ‖err s x‖ ≤ c / x ^ s := by
  intro s x h1 h2 h3 _
  have := h s x (by simpa using h1) (by simpa using h2.le) (by exact_mod_cast h2.ne) (by linarith)
    (by simpa using (by linarith : (0 : ℝ) ≤ x))
  simpa using this

end ZetaErr

open ZetaErr in
theorem OMA.solution : type_of% @OMA.S_mo_330067_c2.main := by
  refine ⟨first, fun c h => ?_, fun c h => ?_⟩
  · have := first 1 c le_rfl (restrict 0 c 1 (by norm_num) le_rfl h)
    simpa using this
  · have := first 2 c (by norm_num) (restrict 1 c 2 (by norm_num) (by norm_num) h)
    have h1 := gamma_lower
    have h2 := Real.log_two_gt_d9
    norm_num at this h1 h2 ⊢
    linarith
