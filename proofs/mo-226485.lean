import OMAStatements.S_mo_226485
import Mathlib

open Metric Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_226485.main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact continuous_pi fun i => continuous_apply (i+1)
  · obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ
    refine ⟨u, ?_⟩
    have h : ∀ n i, (OMA.S_mo_226485.shift^[n] u) i = u (i+n) := by
      intro n
      induction n with
      | zero => intro i; rfl
      | succ n ih =>
        intro i
        rw [Function.iterate_succ_apply']
        show (OMA.S_mo_226485.shift^[n] u) (i+1) = _
        rw [ih]; congr 1; omega
    have : (fun n : ℕ => (OMA.S_mo_226485.shift^[n] u) 0) = u := by
      funext n; rw [h]; simp
    rw [this]; exact hu
  · intro X _ T f x _ _ hd E
    have hres : E ∈ residual ℝ := by
      show (⋂ j, ⋂ N, ⋃ k, eball (f (T^[N+k] (x j))) ((2 : ℝ≥0∞)⁻¹ ^ (N+k+1))) ∈ residual ℝ
      refine countable_iInter_mem.2 fun j => countable_iInter_mem.2 fun N => ?_
      refine residual_of_dense_open (isOpen_iUnion fun k => isOpen_eball) ?_
      have h1 : Dense (range (fun n => f (T^[n] (x j))) \ (fun n => f (T^[n] (x j))) '' Iio N) :=
        Dense.diff_finite (hd j) ((finite_Iio N).image _)
      refine h1.mono ?_
      rintro y ⟨⟨n, rfl⟩, hn⟩
      have hNn : N ≤ n := by
        by_contra h
        exact hn ⟨n, by simpa using h, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
      exact mem_iUnion.2 ⟨k, mem_eball_self (ENNReal.pow_pos (by simp) _)⟩
    refine ⟨hres, ?_, ?_⟩
    · refine IsLeast.csInf_eq ⟨?_, ?_⟩
      · refine ⟨zero_le_one, fun j => Icc (-(j:ℝ)) j, ?_, fun j => ?_⟩
        · intro y _
          obtain ⟨j, hj⟩ := exists_nat_ge |y|
          exact mem_iUnion.2 ⟨j, abs_le.1 hj⟩
        · refine ⟨2*j+1, by positivity, fun k hk => ?_⟩
          have hk' : (0:ℝ) < k := by exact_mod_cast hk
          refine ⟨2*j*k+1, fun i => -(j:ℝ) + (i:ℕ)/(k:ℝ), ?_, ?_⟩
          · rw [Real.rpow_one]
            have : (1:ℝ) ≤ k := by exact_mod_cast hk
            push_cast; nlinarith
          · intro y hy
            have h0 : 0 ≤ (y + j) * k := mul_nonneg (by linarith [hy.1]) hk'.le
            have h1 : ⌊(y + j) * k⌋₊ < 2*j*k+1 := by
              rw [Nat.floor_lt h0]
              push_cast
              nlinarith [hy.2]
            refine mem_iUnion.2 ⟨⟨_, h1⟩, ?_⟩
            have h2 := Nat.floor_le h0
            have h3 := Nat.lt_floor_add_one ((y + j) * k)
            have e : y - (-(j:ℝ) + (⌊(y + j) * k⌋₊ : ℝ)/k) = ((y+j)*k - ⌊(y + j) * k⌋₊)/k := by
              field_simp
              ring
            rw [mem_closedBall, Real.dist_eq]
            dsimp only
            rw [e, abs_of_nonneg (div_nonneg (by linarith) hk'.le)]
            gcongr
            linarith
      · rintro s ⟨hs0, A, hcov, hA⟩
        have : ∃ j, (interior (closure (A j))).Nonempty := by
          by_contra h
          have h' : (⋂ j, (closure (A j))ᶜ) ∈ residual ℝ := by
            refine countable_iInter_mem.2 fun j => residual_of_dense_open isClosed_closure.isOpen_compl ?_
            rw [← interior_eq_empty_iff_dense_compl]
            exact not_nonempty_iff_eq_empty.1 fun hn => h ⟨j, hn⟩
          obtain ⟨y, hy1, hy2⟩ := (dense_of_mem_residual (inter_mem hres h')).nonempty
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy1)
          exact mem_iInter.1 hy2 j (subset_closure hj)
        obtain ⟨j, y, hy⟩ := this
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
        by_contra hs
        push Not at hs
        obtain ⟨C, hC, hbox⟩ := hA j
        have key : ∀ k : ℕ, 0 < k → ε ≤ C * (k:ℝ)^(-(1-s)) := by
          intro k hk
          have hk' : (0:ℝ) < k := by exact_mod_cast hk
          obtain ⟨m, c, hm, hc⟩ := hbox k hk
          have h1 : ball y ε ⊆ ⋃ i, closedBall (c i) (1 / (k : ℝ)) :=
            hball.trans (interior_subset.trans (closure_minimal hc
              (isClosed_iUnion_of_finite fun i => isClosed_closedBall)))
          have h2 := (measure_mono (μ := volume) h1).trans (measure_iUnion_fintype_le _ _)
          simp only [Real.volume_ball, Real.volume_closedBall, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at h2
          rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
          have h3 : (m:ℝ) * (2 * (1/(k:ℝ))) ≤ C * (k:ℝ)^s * (2 * (1/(k:ℝ))) :=
            mul_le_mul_of_nonneg_right hm (by positivity)
          have e : (k:ℝ)^(-(1-s)) = (k:ℝ)^s * (1/(k:ℝ)) := by
            rw [neg_sub, Real.rpow_sub hk', Real.rpow_one]; ring
          rw [e]
          nlinarith
        have ht : Tendsto (fun k : ℕ => C * (k:ℝ)^(-(1-s))) atTop (𝓝 (C * 0)) :=
          ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s)).comp
            tendsto_natCast_atTop_atTop).const_mul C
        rw [mul_zero] at ht
        have := ge_of_tendsto ht (eventually_atTop.2 ⟨1, fun k hk => key k hk⟩)
        linarith
    · refine le_antisymm (dimH_le fun d hdim => ?_) zero_le
      by_contra hd0
      have hd0' : (0:ℝ) < d := by
        have : 0 < d := pos_iff_ne_zero.2 fun h => hd0 (by simp [h])
        exact_mod_cast this
      set q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (d:ℝ) with hq
      have hq1 : q < 1 := ENNReal.rpow_lt_one (by norm_num) hd0'
      have hsum : ∑' k : ℕ, q^k ≠ ∞ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'
      have hdiam : ∀ N k : ℕ, ediam (eball (f (T^[N+k] (x 0))) ((2 : ℝ≥0∞)⁻¹ ^ (N+k+1)))
          ≤ (2 : ℝ≥0∞)⁻¹ ^ (N+k) := by
        intro N k
        refine ediam_eball_le.trans (le_of_eq ?_)
        rw [pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      have h0 : Tendsto (fun N : ℕ => (2 : ℝ≥0∞)⁻¹ ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      have hle := Measure.hausdorffMeasure_le_liminf_tsum (d:ℝ) E (l := atTop)
        (fun N : ℕ => (2 : ℝ≥0∞)⁻¹ ^ N) h0
        (fun N k => eball (f (T^[N+k] (x 0))) ((2 : ℝ≥0∞)⁻¹ ^ (N+k+1)))
        (Eventually.of_forall fun N k => (hdiam N k).trans
          (pow_le_pow_of_le_one zero_le (by norm_num) (Nat.le_add_right _ _)))
        (Eventually.of_forall fun N => by
          intro y hy
          exact mem_iInter.1 (mem_iInter.1 hy 0) N)
      have hb : ∀ N : ℕ, ∑' k, ediam (eball (f (T^[N+k] (x 0))) ((2 : ℝ≥0∞)⁻¹ ^ (N+k+1))) ^ (d:ℝ)
          ≤ q^N * ∑' k : ℕ, q^k := by
        intro N
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun k => ?_
        refine (ENNReal.rpow_le_rpow (hdiam N k) hd0'.le).trans (le_of_eq ?_)
        rw [← pow_add, hq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm]
      have ht : Tendsto (fun N : ℕ => q^N * ∑' k : ℕ, q^k) atTop (𝓝 (0 * ∑' k : ℕ, q^k)) :=
        ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1) (Or.inr hsum)
      rw [zero_mul] at ht
      have : μH[(d:ℝ)] E ≤ 0 :=
        hle.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans ht.liminf_eq.le)
      rw [hdim] at this
      exact absurd this (by simp)
