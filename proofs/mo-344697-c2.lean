import OMAStatements.S_mo_344697_c2

open OMA.S_mo_344697_c2 Set MeasureTheory

namespace HyperbolicProfile

private noncomputable def F (p : Meridian) (x : ℝ) :=
  -p.u x + p.ρ x * p.v x / p.z x

private noncomputable def density (p : Meridian) (x : ℝ) := p.ρ x / p.z x ^ 2

private lemma density_nonneg (p : Meridian) {x : ℝ} (hx : x ∈ Icc 0 p.L) :
    0 ≤ density p x := by
  apply div_nonneg _ (sq_nonneg _)
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, p.poles.1]
  rcases hx.2.eq_or_lt with h' | h'
  · rw [h', p.poles.2]
  exact (p.radial x ⟨h, h'⟩).le

private lemma derivativeIdentity {z ρ u v k b : ℝ}
    (hz : 0 < z) (hu : u^2 + v^2 = 1) (hb : ρ * (b - u) = z * v) :
    -(-(k*v)) + ((u*v + ρ*(k*u))*z - ρ*v*v) / z^2 =
      ((z*k + u)*b - 1) * (ρ / z^2) := by
  field_simp
  linear_combination -ρ * hu - (z*k + u) * hb

private lemma derivative (p : Meridian) {x : ℝ} (hx : x ∈ Icc 0 p.L) :
    HasDerivAt (F p) ((p.a x * p.b x - 1) * density p x) x := by
  unfold Meridian.a density
  rw [← derivativeIdentity (k := p.k x) (p.height x hx) (p.unitSpeed x hx) (p.parallel x hx)]
  exact (p.du x hx).neg.add (((p.dρ x hx).mul (p.dv x hx)).div
    (p.dz x hx) (p.height x hx).ne')

private lemma zero_parallel (p : Meridian) {x : ℝ} (hx : x ∈ Ioo 0 p.L)
    (hb : p.b x = 0) : 1 ≤ F p x := by
  have h := Ioo_subset_Icc_self hx
  have hz := p.height x h
  have hv := p.up x h
  have hρ := p.radial x hx
  have hq := p.parallel x h
  rw [hb, zero_sub] at hq
  have hu : 0 ≤ -p.u x := by
    apply le_of_mul_le_mul_left _ hρ
    rw [mul_zero, hq]
    exact mul_nonneg hz.le hv
  have hu' : -p.u x ≤ 1 := by
    nlinarith [p.unitSpeed x h, sq_nonneg (p.v x), sq_nonneg (p.u x + 1)]
  have prod : -p.u x * F p x = 1 := by
    have hv' : -p.u x * (p.ρ x * p.v x / p.z x) = p.v x ^ 2 := by
      rw [← mul_div_assoc, ← mul_assoc, mul_comm (-p.u x), hq]
      field_simp
    unfold F
    rw [mul_add, hv', neg_mul_neg, ← sq, p.unitSpeed x h]
  have hf : 0 ≤ F p x := add_nonneg hu (div_nonneg (mul_nonneg hρ.le hv) hz.le)
  exact prod.symm.le.trans (mul_le_of_le_one_left hf hu')

-- The mean bound controls a*b up to the first zero of b. By then F has
-- already traversed at least the full difference between its pole values.
private lemma stop (p : Meridian) :
    ∃ T ∈ Icc 0 p.L, 1 ≤ F p T ∧ ∀ x ∈ Icc 0 T, 0 ≤ p.b x := by
  have h0 : (0 : ℝ) ∈ Icc 0 p.L := ⟨le_rfl, p.length_pos.le⟩
  have hclos : (0 : ℝ) ∈ closure (Ioo 0 p.L) := by
    rw [closure_Ioo p.length_pos.ne]
    exact h0
  have hu : p.u 0 ≤ p.b 0 := by
    apply ContinuousWithinAt.closure_le hclos (p.du 0 h0).continuousAt.continuousWithinAt
      ((p.cb 0 h0).mono Ioo_subset_Icc_self)
    intro x hx
    have h := Ioo_subset_Icc_self hx
    apply sub_nonneg.mp
    apply le_of_mul_le_mul_left _ (p.radial x hx)
    rw [mul_zero, p.parallel x h]
    exact mul_nonneg (p.height x h).le (p.up x h)
  rw [p.tangent.1] at hu
  have hbottom : 0 < p.b 0 := lt_of_lt_of_le zero_lt_one hu
  let Z := Icc 0 p.L ∩ p.b ⁻¹' ({0} : Set ℝ)
  have hc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (p.cb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨T, ht, hl⟩ := (hc.union (isCompact_singleton (x := p.L))).exists_isLeast
    ⟨p.L, Or.inr rfl⟩
  have htL : T ∈ Icc 0 p.L := by
    rcases ht with h | h
    · exact h.1
    · rw [show T = p.L from h]
      exact ⟨p.length_pos.le, le_rfl⟩
  refine ⟨T, htL, ?_, ?_⟩
  · rcases htL.2.eq_or_lt with h | h
    · simp [h, F, p.poles.2, p.tangent.2]
    have hzero : p.b T = 0 := (ht.resolve_right h.ne).2
    have ht0 : 0 < T := by
      refine lt_of_le_of_ne htL.1 ?_
      intro he
      exact hbottom.ne' (he.symm ▸ hzero)
    exact zero_parallel p ⟨ht0, h⟩ hzero
  · intro x hx
    by_contra! hn
    have hxl := hx.2.trans htL.2
    obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hx.1
      (p.cb.mono (Icc_subset_Icc_right hxl)) (show (0 : ℝ) ∈ Icc (p.b x) (p.b 0)
        from ⟨hn.le, hbottom.le⟩)
    have ht' : T ≤ y := hl (Or.inl ⟨⟨hy.1, hy.2.trans hxl⟩, he⟩)
    exact hn.ne ((le_antisymm hy.2 (hx.2.trans ht')) ▸ he)

private lemma curvature {a b r : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hm : (a + b) / 2 ≤ Real.cosh r / Real.sinh r) :
    Real.sinh r ^ 2 * (a * b - 1) ≤ 1 := by
  have hs : 0 < Real.sinh r := by
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)
  have h : a * b ≤ (Real.cosh r / Real.sinh r) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hm hb,
      sq_nonneg (Real.cosh r / Real.sinh r - b)]
  have h' := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sinh r))
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne'), Real.cosh_sq] at h'
  nlinarith only [h']

private lemma comparison (p : Meridian) (r : ℝ) (hr : 0 < r)
    (hm : ∀ x ∈ Icc 0 p.L, (p.a x + p.b x) / 2 ≤ Real.cosh r / Real.sinh r) :
    2 * Real.sinh r ^ 2 ≤ ∫ x in (0 : ℝ)..p.L, density p x := by
  obtain ⟨T, ht, hF, hb⟩ := stop p
  have sub : Icc 0 T ⊆ Icc 0 p.L := Icc_subset_Icc_right ht.2
  have cr : ContinuousOn p.ρ (Icc 0 p.L) :=
    continuousOn_of_forall_continuousAt fun x hx => (p.dρ x hx).continuousAt
  have cz : ContinuousOn p.z (Icc 0 p.L) :=
    continuousOn_of_forall_continuousAt fun x hx => (p.dz x hx).continuousAt
  have cu : ContinuousOn p.u (Icc 0 p.L) :=
    continuousOn_of_forall_continuousAt fun x hx => (p.du x hx).continuousAt
  have cw : ContinuousOn (density p) (Icc 0 p.L) :=
    cr.div (cz.pow 2) fun x hx => pow_ne_zero 2 (p.height x hx).ne'
  have ca : ContinuousOn p.a (Icc 0 p.L) := (cz.mul p.ck).add cu
  let G := fun x => (p.a x * p.b x - 1) * density p x
  have cg : ContinuousOn G (Icc 0 p.L) :=
    ((ca.mul p.cb).sub continuousOn_const).mul cw
  have ig : IntervalIntegrable G volume 0 T := (cg.mono sub).intervalIntegrable_of_Icc ht.1
  have iw : IntervalIntegrable (density p) volume 0 T :=
    (cw.mono sub).intervalIntegrable_of_Icc ht.1
  have hd : ∀ x ∈ uIcc 0 T, HasDerivAt (F p) (G x) x := by
    rw [uIcc_of_le ht.1]
    exact fun x hx => derivative p (sub hx)
  have hg : 2 ≤ ∫ x in (0 : ℝ)..T, G x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ig]
    have h0 : F p 0 = -1 := by simp [F, p.poles.1, p.tangent.1]
    linarith
  calc
    2 * Real.sinh r ^ 2 ≤ Real.sinh r ^ 2 * (∫ x in (0 : ℝ)..T, G x) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = ∫ x in (0 : ℝ)..T, Real.sinh r ^ 2 * G x :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ x in (0 : ℝ)..T, density p x := by
      apply intervalIntegral.integral_mono_on ht.1 (ig.const_mul _) iw
      intro x hx
      unfold G
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (density_nonneg p (sub hx))
        (curvature hr (hb x hx) (hm x (sub hx)))
    _ ≤ ∫ x in (0 : ℝ)..p.L, density p x := by
      have irest : IntervalIntegrable (density p) volume T p.L :=
        (cw.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      rw [← intervalIntegral.integral_add_adjacent_intervals iw irest]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.2
        (fun x hx => density_nonneg p (Icc_subset_Icc_left ht.1 hx)))

end HyperbolicProfile

theorem OMA.solution : type_of% @OMA.S_mo_344697_c2.main := by
  intro p r hr hm
  rw [show 4 * Real.pi * Real.sinh r ^ 2 = 2 * Real.pi * (2 * Real.sinh r ^ 2) by ring]
  exact mul_le_mul_of_nonneg_left (HyperbolicProfile.comparison p r hr hm)
    (mul_nonneg (by norm_num) Real.pi_pos.le)
