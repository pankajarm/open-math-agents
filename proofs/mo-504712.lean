import OMAStatements.S_mo_504712

namespace OMA.S_mo_504712.Sol5
open OMA.S_mo_504712
open scoped Topology

lemma pos_of (p : ℝ × ℝ) (h : p ≠ 0) : 0 < p.1^2+p.2^2 := by
  have : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra hc; push Not at hc; apply h; exact Prod.ext hc.1 hc.2
  rcases this with h1 | h1
  · have := pow_pos (abs_pos.2 h1) 2; rw [sq_abs] at this; nlinarith [sq_nonneg p.2]
  · have := pow_pos (abs_pos.2 h1) 2; rw [sq_abs] at this; nlinarith [sq_nonneg p.1]

lemma r_pos (u v : ℝ) (h : 0 < u^2+v^2) : 0 < r (u,v) := Real.sqrt_pos.2 h
lemma r_sq (u v : ℝ) : r (u,v)^2 = u^2+v^2 := Real.sq_sqrt (by positivity)

lemma hd1 (u v : ℝ) (h : 0 < u^2+v^2) : HasDerivAt (fun s => r (s, v)) (u / r (u,v)) u := by
  have h1 : HasDerivAt (fun s : ℝ => s^2 + v^2) (2*u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (v^2)
  have := h1.sqrt h.ne'
  simp only [r] at this ⊢
  convert this using 1
  have := r_pos u v h; simp only [r] at this
  field_simp

lemma hd2 (u v : ℝ) (h : 0 < u^2+v^2) : HasDerivAt (fun s => r (u, s)) (v / r (u,v)) v := by
  have h1 : HasDerivAt (fun s : ℝ => u^2 + s^2) (2*v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add (u^2)
  have := h1.sqrt h.ne'
  simp only [r] at this ⊢
  convert this using 1
  have := r_pos u v h; simp only [r] at this
  field_simp

lemma Xu_eq (u v : ℝ) (h : 0 < u^2+v^2) : Xu (u,v) = ![u / r (u,v), 1, 0, u / r (u,v)] := by
  unfold Xu
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [X] using hd1 u v h
  · simp [X]; exact hasDerivAt_id' u
  · simpa [X] using hasDerivAt_const u v
  · simpa [X] using hd1 u v h

lemma Xv_eq (u v : ℝ) (h : 0 < u^2+v^2) : Xv (u,v) = ![v / r (u,v), 0, 1, v / r (u,v)] := by
  unfold Xv
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [X] using hd2 u v h
  · simpa [X] using hasDerivAt_const v u
  · simp [X]; exact hasDerivAt_id' v
  · simpa [X] using hd2 u v h


lemma ev1 (u v : ℝ) (h : 0 < u^2+v^2) : ∀ᶠ s in 𝓝 u, 0 < s^2+v^2 :=
  ContinuousAt.eventually_lt continuousAt_const (by fun_prop) h

lemma ev2 (u v : ℝ) (h : 0 < u^2+v^2) : ∀ᶠ s in 𝓝 v, 0 < u^2+s^2 :=
  ContinuousAt.eventually_lt continuousAt_const (by fun_prop) h

lemma q1 (u v : ℝ) (h : 0 < u^2+v^2) :
    HasDerivAt (fun s => s / r (s, v)) (v^2 / r (u,v)^3) u := by
  have : HasDerivAt (fun s => s / r (s, v)) _ u := (hasDerivAt_id' u).div (hd1 u v h) (r_pos u v h).ne'
  refine this.congr_deriv ?_
  have h0 := r_pos u v h
  have h2 := r_sq u v
  field_simp
  linear_combination h2

lemma q2 (u v : ℝ) (h : 0 < u^2+v^2) :
    HasDerivAt (fun s => s / r (u, s)) (u^2 / r (u,v)^3) v := by
  have : HasDerivAt (fun s => s / r (u, s)) _ v := (hasDerivAt_id' v).div (hd2 u v h) (r_pos u v h).ne'
  refine this.congr_deriv ?_
  have h0 := r_pos u v h
  have h2 := r_sq u v
  field_simp
  linear_combination h2

lemma Xuu_eq (u v : ℝ) (h : 0 < u^2+v^2) :
    Xuu (u,v) = ![v^2 / r (u,v)^3, 0, 0, v^2 / r (u,v)^3] := by
  unfold Xuu
  have e : (fun s => Xu (s, v)) =ᶠ[𝓝 u] (fun s => ![s / r (s,v), 1, 0, s / r (s,v)]) := by
    filter_upwards [ev1 u v h] with s hs
    exact Xu_eq s v hs
  simp only
  rw [e.deriv_eq]
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using q1 u v h
  · simpa using hasDerivAt_const u (1:ℝ)
  · simpa using hasDerivAt_const u (0:ℝ)
  · simpa using q1 u v h

lemma Xvv_eq (u v : ℝ) (h : 0 < u^2+v^2) :
    Xvv (u,v) = ![u^2 / r (u,v)^3, 0, 0, u^2 / r (u,v)^3] := by
  unfold Xvv
  have e : (fun s => Xv (u, s)) =ᶠ[𝓝 v] (fun s => ![s / r (u,s), 0, 1, s / r (u,s)]) := by
    filter_upwards [ev2 u v h] with s hs
    exact Xv_eq u s hs
  simp only
  rw [e.deriv_eq]
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using q2 u v h
  · simpa using hasDerivAt_const v (0:ℝ)
  · simpa using hasDerivAt_const v (1:ℝ)
  · simpa using q2 u v h


lemma sum_eq (u v : ℝ) (h : 0 < u^2+v^2) : Xuu (u,v) + Xvv (u,v) = (1 / r (u,v)) • k := by
  have h0 := r_pos u v h
  have h2 := r_sq u v
  rw [Xuu_eq u v h, Xvv_eq u v h]
  ext i; fin_cases i <;> simp [k]
  all_goals field_simp
  all_goals linear_combination (-1:ℝ) * h2

end OMA.S_mo_504712.Sol5

open OMA.S_mo_504712 OMA.S_mo_504712.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_504712.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, v⟩ hp
    have h := pos_of _ hp
    simp only at h
    have h0 := r_pos u v h
    have h2 := r_sq u v
    rw [sum_eq u v h, Xu_eq u v h, Xv_eq u v h]
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    all_goals simp [eta, k]
    all_goals try field_simp
    all_goals try linear_combination h2
    all_goals try exact h0.ne'
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp [X, r] <;> fun_prop
  · intro hd
    have h1 := differentiableAt_pi.1 hd 0
    have h3 : DifferentiableAt ℝ ((fun p => X p 0) ∘ (fun s : ℝ => (s,(0:ℝ)))) 0 := by
      apply DifferentiableAt.comp
      · exact h1
      · fun_prop
    have e : ((fun p => X p 0) ∘ (fun s : ℝ => (s,(0:ℝ)))) = abs := by
      funext s; simp [X, r, Real.sqrt_sq_eq_abs]
    rw [e] at h3
    exact not_differentiableAt_abs_zero h3
  · simp [eta, k]
  · intro h; have := congrFun h 0; simp [k] at this
  · intro C δ hδ
    set t := min (δ/2) (1/(|C|+1)) with ht_def
    have ht : 0 < t := lt_min (by linarith) (by positivity)
    have hle : t ≤ 1/(|C|+1) := min_le_right _ _
    have hle2 : t ≤ δ/2 := min_le_left _ _
    refine ⟨(t,0), ?_, ?_, ?_⟩
    · simp [ht.ne']
    · simp [abs_of_pos ht]
      exact ⟨by linarith, hδ⟩
    · have h := (by positivity : (0:ℝ) < t^2 + 0^2)
      rw [sum_eq t 0 h]
      have hr : r (t,0) = t := by simp [r, Real.sqrt_sq ht.le]
      simp [hr, k]
      have := one_div_le_one_div_of_le ht hle
      simp only [one_div_one_div] at this
      rw [one_div] at this
      linarith [le_abs_self C]
