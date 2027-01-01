import OMAStatements.S_arxiv_2410_02020_c2
import Mathlib

open Filter Topology OMA.S_arxiv_2410_02020_c2

namespace ChainODE

/-- A function with zero derivative on `t > 0` is constant there. -/
lemma const_of_deriv {f : ℝ → ℝ} (h : ∀ t > 0, HasDerivAt f 0 t) : ∀ t > 0, f t = f 1 := by
  intro t ht
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (isPreconnected_Ioi)
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) ht (Set.mem_Ioi.2 one_pos)

/-- Upper bound on increments from an upper bound on the derivative. -/
lemma incr {f f' : ℝ → ℝ} (h : ∀ t > 0, HasDerivAt f (f' t) t) {a C : ℝ} (ha : 0 < a)
    (hC : ∀ t ≥ a, f' t ≤ C) : ∀ t ≥ a, f t - f a ≤ C * (t - a) := by
  intro t ht
  refine (convex_Ici a).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (h x (ha.trans_le hx)).continuousAt.continuousWithinAt)
    (fun x hx => ?_) (fun x hx => ?_) a (Set.mem_Ici.2 le_rfl) t ht ht
  · rw [interior_Ici] at hx
    exact (h x (ha.trans hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [(h x (ha.trans hx)).deriv]
    exact hC x (le_of_lt hx)

/-- A linear upper bound of negative slope contradicts positivity. -/
lemma no_neg {f : ℝ → ℝ} {a C : ℝ} (hf : ∀ t ≥ a, 0 ≤ f t) (hC : C < 0)
    (h : ∀ t ≥ a, f t - f a ≤ C * (t - a)) : False := by
  have hp : 0 < (f a + 1) / (-C) := div_pos (by linarith [hf a le_rfl]) (by linarith)
  have h1 := h (a + (f a + 1) / (-C)) (by linarith)
  have h2 := hf (a + (f a + 1) / (-C)) (by linarith)
  have h3 : C * (a + (f a + 1) / (-C) - a) = -(f a + 1) := by
    have : C ≠ 0 := hC.ne
    field_simp
    ring
  linarith

variable {m : ℕ} {r v : ℝ → ℝ}

lemma energy_deriv (hm : 1 ≤ m) (h : IsChain m r v) :
    ∀ t > 0, HasDerivAt (energy m r v) 0 t := by
  intro t ht
  obtain ⟨h0, h1, h2⟩ := h t ht
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hd : (m : ℝ) * r t ^ (2 * m) ≠ 0 := by positivity
  have := (h2.pow 2).sub ((hasDerivAt_const t (1 : ℝ)).div ((h1.pow (2 * m)).const_mul (m : ℝ)) hd)
  refine this.congr_deriv ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [Pi.pow_apply, e]
  have := h0.ne'
  push_cast at hm' ⊢
  field_simp
  ring

lemma v_nonneg (h : IsChain m r v) : ∀ t > 0, 0 ≤ v t := by
  intro t ht
  by_contra hv
  push Not at hv
  have hmono : ∀ s ≥ t, v s ≤ v t := by
    intro s hs
    have := incr (fun t ht => (h t ht).2.2) ht (C := 0) (fun s hs => by
      have := (h s (ht.trans_le hs)).1
      have : 0 < 1 / r s ^ (2 * m + 1) := by positivity
      linarith) s hs
    linarith
  exact no_neg (fun s hs => (h s (ht.trans_le hs)).1.le) hv
    (incr (fun t ht => (h t ht).2.1) ht hmono)

lemma r_mono (h : IsChain m r v) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : r a ≤ r b := by
  have := incr (f := fun t => -r t) (f' := fun t => -v t) (fun t ht => (h t ht).2.1.neg) ha (C := 0)
    (fun s hs => by linarith [v_nonneg h s (ha.trans_le hs)]) b hab
  simp at this
  linarith

lemma r_tendsto (h : IsChain m r v) : Tendsto r atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have : ∃ t ≥ 1, M ≤ r t := by
    by_contra hcon
    push Not at hcon
    have hM : 0 < M := (h 1 one_pos).1.trans (hcon 1 le_rfl)
    have hC : -(1 / M ^ (2 * m + 1)) < 0 := by
      have : 0 < 1 / M ^ (2 * m + 1) := by positivity
      linarith
    refine no_neg (fun s hs => v_nonneg h s (one_pos.trans_le hs)) hC
      (incr (fun t ht => (h t ht).2.2) one_pos fun s hs => ?_)
    have h0 := (h s (one_pos.trans_le hs)).1
    have := hcon s hs
    gcongr
  obtain ⟨t, ht, hM⟩ := this
  filter_upwards [eventually_ge_atTop t] with s hs
  exact hM.trans (r_mono h (one_pos.trans_le ht) hs)

/-- The derivative of `r^(m+1)`. -/
lemma pow_deriv (h : IsChain m r v) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => r t ^ (m + 1)) ((m + 1) * r t ^ m * v t) t := by
  have := (h t ht).2.1.pow (m + 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at this
  exact this

end ChainODE

open ChainODE in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_02020_c2.main := by
  intro m hm
  have hm0 : (0 : ℝ) < m := by positivity
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hss : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm0.le
  refine ⟨fun r v h => ?_, fun c hc => ?_⟩
  · have hE := const_of_deriv (energy_deriv hm h)
    set E := energy m r v 1 with hEdef
    have hr := r_tendsto h
    have hsq : ∀ t > 0, v t ^ 2 = E + 1 / (m * r t ^ (2 * m)) := fun t ht => by
      have := hE t ht
      unfold energy at this
      linarith
    have hlim : Tendsto (fun t => v t ^ 2) atTop (𝓝 E) := by
      have h1 : Tendsto (fun t => (m : ℝ) * r t ^ (2 * m)) atTop atTop :=
        ((tendsto_pow_atTop (by omega)).comp hr).const_mul_atTop hm0
      have h2 : Tendsto (fun t => E + 1 / (m * r t ^ (2 * m))) atTop (𝓝 (E + 0)) := by
        refine tendsto_const_nhds.add ?_
        have h3 := h1.inv_tendsto_atTop
        refine h3.congr fun t => ?_
        simp only [Pi.inv_apply, one_div]
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (hsq t ht).symm
    have hE0 : 0 ≤ E := ge_of_tendsto' hlim fun t => sq_nonneg _
    have hv : Tendsto v atTop (𝓝 √E) := by
      refine (hlim.sqrt).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact Real.sqrt_sq (v_nonneg h t ht)
    refine ⟨E, hE0, hE, hr, hv, ⟨fun h0 => ?_, fun h0 => ?_⟩, ⟨fun h0 => ?_, ?_⟩⟩
    · exact (Real.sqrt_eq_zero hE0).1 (tendsto_nhds_unique hv h0)
    · simpa [h0] using hv
    · have hvel : ∀ t > 0, r t ^ m * v t = 1 / √m := by
        intro t ht
        have h1 := (h t ht).1
        have h2 := v_nonneg h t ht
        have h3 := hsq t ht
        rw [h0, zero_add] at h3
        have h4 : (r t ^ m * v t) ^ 2 = (1 / √(m : ℝ)) ^ 2 := by
          rw [mul_pow, h3, div_pow, Real.sq_sqrt hm0.le, ← pow_mul, mul_comm m 2]
          field_simp
        exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h4
      have hc := const_of_deriv (f := fun t => r t ^ (m + 1) - (m + 1) / √m * t) (fun t ht => by
        refine ((pow_deriv h ht).sub ((hasDerivAt_id t).const_mul ((m + 1) / √(m : ℝ)))).congr_deriv ?_
        rw [mul_assoc, hvel t ht]
        ring)
      refine ⟨r 1 ^ (m + 1) - (m + 1) / √m * 1, ?_, fun t ht => by have := hc t ht; linarith⟩
      by_contra hneg
      push Not at hneg
      set c := r 1 ^ (m + 1) - (m + 1) / √(m : ℝ) * 1
      have hA : 0 < ((m : ℝ) + 1) / √m := by positivity
      have ht : 0 < -c / (((m : ℝ) + 1) / √m) := div_pos (by linarith) hA
      have h1 := hc _ ht
      have h2 := (h _ ht).1
      have h3 := pow_pos h2 (m + 1)
      rw [mul_div_cancel₀ _ hA.ne'] at h1
      linarith
    · rintro ⟨c, -, hf⟩
      have h1 := (h 1 one_pos).1
      have hd : HasDerivAt (fun t => r t ^ (m + 1)) ((m + 1) / √m) 1 := by
        have : HasDerivAt (fun t : ℝ => (m + 1) / √(m : ℝ) * t + c) ((m + 1) / √m) 1 := by
          simpa using ((hasDerivAt_id (1 : ℝ)).const_mul ((m + 1) / √(m : ℝ))).add_const c
        refine this.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds one_pos] with t ht
        exact hf t ht
      have he := (pow_deriv h one_pos).unique hd
      have he' : v 1 = 1 / (√m * r 1 ^ m) := by
        field_simp at he ⊢
        linarith
      rw [hEdef, energy, he', div_pow, mul_pow, Real.sq_sqrt hm0.le, ← pow_mul, mul_comm m 2]
      simp
  · have hA : 0 < ((m : ℝ) + 1) / √m := by positivity
    have hX : ∀ t > 0, 0 < ((m : ℝ) + 1) / √m * t + c := fun t ht => by positivity
    have hpow : ∀ t > 0, ((((m : ℝ) + 1) / √m * t + c) ^ (1 / ((m : ℝ) + 1))) ^ (m + 1)
        = ((m : ℝ) + 1) / √m * t + c := by
      intro t ht
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hX t ht).le]
      have : 1 / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [this, Real.rpow_one]
    set r : ℝ → ℝ := fun t => (((m : ℝ) + 1) / √m * t + c) ^ (1 / ((m : ℝ) + 1)) with hrdef
    have hpos : ∀ t > 0, 0 < r t := fun t ht => Real.rpow_pos_of_pos (hX t ht) _
    have hr' : ∀ t > 0, HasDerivAt r (1 / (√m * r t ^ m)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => (m + 1) / √(m : ℝ) * t + c) ((m + 1) / √m) t := by
        simpa using ((hasDerivAt_id t).const_mul ((m + 1) / √(m : ℝ))).add_const c
      refine (h1.rpow_const (p := 1 / ((m : ℝ) + 1)) (Or.inl (hX t ht).ne')).congr_deriv ?_
      rw [Real.rpow_sub_one (hX t ht).ne']
      change _ * _ * (r t / _) = _
      rw [← hpow t ht]
      change _ * _ * (r t / r t ^ (m + 1)) = _
      have := (hpos t ht).ne'
      field_simp
      ring
    refine ⟨r, fun t => 1 / (√m * r t ^ m), fun t ht => ⟨hpos t ht, hr' t ht, ?_⟩, hpow⟩
    have h0 := (hpos t ht).ne'
    have hd : √(m : ℝ) * r t ^ m ≠ 0 := by positivity
    refine ((hasDerivAt_const t (1 : ℝ)).div (((hr' t ht).pow m).const_mul √(m : ℝ)) hd).congr_deriv ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e : k + 1 - 1 = k := by omega
    simp only [Pi.pow_apply, e]
    have hs0 := hs.ne'
    field_simp
    rw [Real.sq_sqrt hm0.le]
    ring
