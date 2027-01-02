import OMAStatements.S_mo_359590_c2
import Mathlib

open Filter Topology Set OMA.S_mo_359590_c2

namespace P359590

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma fd_grad (h : E → ℝ) (x v : E) : fderiv ℝ h x v = inner ℝ (gradient h x) v := by
  simp [gradient]

lemma grad_cont {h : E → ℝ} (hh : ContDiff ℝ 1 h) : Continuous (gradient h) := by
  have := hh.continuous_fderiv (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp this

/-- Rolle on the chord. -/
lemma rolle {h : E → ℝ} (hh : ContDiff ℝ 1 h) {p q : E} (hs : FreeBoundarySegment h p q) :
    ∃ t ∈ Ioo (0:ℝ) 1, inner ℝ (gradient h (p + t • (q - p))) (gradient h p) = 0 := by
  obtain ⟨hne, hp, hq, -, ⟨a, ha⟩, -⟩ := hs
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h (p + t • (q - p)))
      (fderiv ℝ h (p + t • (q - p)) (q - p)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => p + t • (q - p)) (q - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - p)).const_add p
    exact ((hh.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨t, ht, h0⟩ := exists_hasDerivAt_eq_zero (f := fun t : ℝ => h (p + t • (q - p)))
    (a := 0) (b := 1) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (by simp [hp, hq]) (fun t _ => hd t)
  refine ⟨t, ht, ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hne (by simpa [sub_eq_zero, eq_comm] using ha)
  rw [fd_grad] at h0
  nth_rewrite 2 [ha] at h0
  rw [inner_smul_right] at h0
  exact (mul_eq_zero.1 h0).resolve_left ha0

/-- No collapse. -/
lemma no_collapse {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hreg : ∀ x, h x = 0 → gradient h x ≠ 0)
    {p q : ℕ → E} (hs : ∀ n, FreeBoundarySegment h (p n) (q n)) {x : E}
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 x)) : False := by
  choose t ht h0 using fun n => rolle hh (hs n)
  have hd : Tendsto (fun n => t n • (q n - p n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖q n - p n‖) atTop (𝓝 0) := by
      simpa using (hq.sub hp).norm
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [norm_smul, Real.norm_of_nonneg (ht n).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (ht n).2.le
  have hx : Tendsto (fun n => p n + t n • (q n - p n)) atTop (𝓝 x) := by
    simpa using hp.add hd
  have hg := grad_cont hh
  have hl := ((hg.tendsto x).comp hx).inner (𝕜 := ℝ) ((hg.tendsto x).comp hp)
  have hl' : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (inner ℝ (gradient h x) (gradient h x))) :=
    hl.congr h0
  have he := tendsto_nhds_unique hl' tendsto_const_nhds
  have hx0 : h x = 0 :=
    tendsto_nhds_unique ((hh.continuous.tendsto x).comp hp)
      (tendsto_const_nhds.congr fun n => ((hs n).2.1).symm)
  exact hreg x hx0 (inner_self_eq_zero.1 he)

/-- Proportionality passes to the limit. -/
lemma prop_lim {v g : ℕ → E} {v' g' : E} (hv : Tendsto v atTop (𝓝 v')) (hg : Tendsto g atTop (𝓝 g'))
    (hg' : g' ≠ 0) (h : ∀ n, ∃ a : ℝ, v n = a • g n) : ∃ a : ℝ, v' = a • g' := by
  have hpos : (inner ℝ g' g' : ℝ) ≠ 0 := inner_self_ne_zero.2 hg'
  refine ⟨inner ℝ g' v' / inner ℝ g' g', ?_⟩
  have h1 : Tendsto (fun n => ((inner ℝ (g n) (v n) : ℝ) / inner ℝ (g n) (g n)) • g n) atTop
      (𝓝 (((inner ℝ g' v' : ℝ) / inner ℝ g' g') • g')) :=
    ((hg.inner hv).div (hg.inner hg) hpos).smul hg
  refine tendsto_nhds_unique hv (h1.congr fun n => ?_)
  obtain ⟨a, ha⟩ := h n
  by_cases h0 : g n = 0
  · simp [ha, h0]
  · have : (inner ℝ (g n) (g n) : ℝ) ≠ 0 := inner_self_ne_zero.2 h0
    rw [ha, inner_smul_right, mul_div_assoc, div_self this, mul_one]

lemma iter_aff (p v : E) (k : ℕ) : iteratedDeriv k (fun t : ℝ => p + t • v) =
    if k = 0 then (fun t : ℝ => p + t • v) else if k = 1 then fun _ => v else fun _ => 0 := by
  have h1 : deriv (fun t : ℝ => p + t • v) = fun _ => v := by
    funext t
    have : HasDerivAt (fun t : ℝ => p + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    exact this.deriv
  rcases k with _ | _ | k
  · simp
  · simp [iteratedDeriv_one, h1]
  · have h0 : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0:E)) = fun _ => 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [iteratedDeriv_succ, ih]; simp
    rw [iteratedDeriv_succ', h1, iteratedDeriv_succ']
    simp [h0]

lemma compactness {h : E → ℝ} (hh : ContDiff ℝ 1 h) (hc : IsCompact {x | h x ≤ 0})
    (hreg : ∀ x, h x = 0 → gradient h x ≠ 0) (p q : ℕ → E)
    (hs : ∀ n, FreeBoundarySegment h (p n) (q n)) :
    ∃ (φ : ℕ → ℕ) (p' q' : E), StrictMono φ ∧ FreeBoundarySegment h p' q' ∧
      Tendsto (p ∘ φ) atTop (𝓝 p') ∧ Tendsto (q ∘ φ) atTop (𝓝 q') := by
  obtain ⟨⟨p', q'⟩, -, φ, hφ, hl⟩ := (hc.prod hc).tendsto_subseq (x := fun n => (p n, q n))
    (fun n => ⟨(hs n).2.1.le, (hs n).2.2.1.le⟩)
  have hp : Tendsto (p ∘ φ) atTop (𝓝 p') := (continuous_fst.tendsto _).comp hl
  have hq : Tendsto (q ∘ φ) atTop (𝓝 q') := (continuous_snd.tendsto _).comp hl
  have hp0 : h p' = 0 := tendsto_nhds_unique ((hh.continuous.tendsto p').comp hp)
      (tendsto_const_nhds.congr fun n => ((hs (φ n)).2.1).symm)
  have hq0 : h q' = 0 := tendsto_nhds_unique ((hh.continuous.tendsto q').comp hq)
      (tendsto_const_nhds.congr fun n => ((hs (φ n)).2.2.1).symm)
  have hg := grad_cont hh
  refine ⟨φ, p', q', hφ, ⟨?_, hp0, hq0, ?_, ?_, ?_⟩, hp, hq⟩
  · rintro rfl
    exact no_collapse hh hreg (fun n => hs (φ n)) hp hq
  · rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : Tendsto (fun n => h (a • p (φ n) + b • q (φ n))) atTop (𝓝 (h (a • p' + b • q'))) :=
      (hh.continuous.tendsto _).comp ((hp.const_smul a).add (hq.const_smul b))
    exact le_of_tendsto' h1 fun n => (hs (φ n)).2.2.2.1 _ ⟨a, b, ha, hb, hab, rfl⟩
  · exact prop_lim (hq.sub hp) ((hg.tendsto p').comp hp) (hreg _ hp0)
      fun n => (hs (φ n)).2.2.2.2.1
  · exact prop_lim (hq.sub hp) ((hg.tendsto q').comp hq) (hreg _ hq0)
      fun n => (hs (φ n)).2.2.2.2.2

lemma unif {p v : ℕ → E} {p' v' : E} (hp : Tendsto p atTop (𝓝 p')) (hv : Tendsto v atTop (𝓝 v')) :
    TendstoUniformlyOn (fun n (t : ℝ) => p n + t • v n) (fun t => p' + t • v') atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hp (ε/2) (by positivity),
    Metric.tendsto_nhds.1 hv (ε/2) (by positivity)] with n h1 h2 t ht
  rw [dist_comm]
  calc dist (p n + t • v n) (p' + t • v') ≤ dist (p n) p' + dist (t • v n) (t • v') :=
        dist_add_add_le _ _ _ _
    _ ≤ dist (p n) p' + dist (v n) v' := by
        gcongr
        rw [dist_smul₀, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left dist_nonneg ht.2
    _ < ε := by linarith

end P359590

open P359590 in
theorem OMA.solution : type_of% @OMA.S_mo_359590_c2.main := by
  intro E _ _ _ h hh hc hreg
  refine ⟨?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    choose p q hs hd using fun n : ℕ => hcon (1 / ((n:ℝ) + 1)) (by positivity)
    obtain ⟨φ, p', q', hφ, hs', hp, hq⟩ := compactness hh hc hreg p q hs
    have h1 : Tendsto (fun n => dist (p (φ n)) (q (φ n))) atTop (𝓝 (dist p' q')) := hp.dist hq
    have h2 : Tendsto (fun n => 1 / (((φ n : ℕ):ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => (hd (φ n)).le
    exact hs'.1 (dist_le_zero.1 h3)
  · intro p q hs
    obtain ⟨φ, p', q', hφ, hs', hp, hq⟩ := compactness hh hc hreg p q hs
    refine ⟨φ, p', q', hφ, hs', fun k => ?_⟩
    have hv : Tendsto (fun n => q (φ n) - p (φ n)) atTop (𝓝 (q' - p')) := hq.sub hp
    simp only [iter_aff]
    rcases k with _ | _ | k
    · simpa using unif hp hv
    · simpa using hv.tendstoUniformlyOn_const (Icc (0:ℝ) 1)
    · simpa using (tendsto_const_nhds (x := (0:E)) (f := (atTop : Filter ℕ))).tendstoUniformlyOn_const (Icc (0:ℝ) 1)
