import OMAStatements.S_mo_337325
import Mathlib

open OMA.S_mo_337325 Set Filter Topology MeasureTheory

namespace OMA_H_S

variable {Ω M : Type*} [MetricSpace M]

lemma closed_good [TopologicalSpace Ω] (X : Ω → ℝ → M) (hX : ∀ t, Continuous (fun ω => X ω t)) (α C : ℝ) :
    IsClosed (good X α C) := by
  unfold good
  simp only [setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ((hX s).dist (hX t)) continuous_const

lemma closed_tests [TopologicalSpace Ω] (X : Ω → ℝ → M) (hX : ∀ t, Continuous (fun ω => X ω t)) (α C : ℝ) (N L : ℕ) :
    IsClosed (tests X α N C L) := by
  unfold tests
  simp only [setOf_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((hX _).dist (hX _)) continuous_const

lemma good_sub (X : Ω → ℝ → M) (α C : ℝ) (N L : ℕ) : good X α C ⊆ tests X α N C L := by
  intro ω h m _ i j hij hj _
  have p : (0:ℝ) < 2^m := by positivity
  apply h
  · unfold tick; positivity
  · unfold tick; gcongr
  · unfold tick
    rw [div_le_one p]
    exact_mod_cast hj

lemma chain (X : Ω → ℝ → M) (α C B : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hB : 0 ≤ B) (N : ℕ) (hN : 2 ≤ N)
    (hl : loss α N < 1) (ω : Ω) (hω : ω ∈ good X α B)
    (ht : ∀ L, ω ∈ tests X α N ((1 - loss α N) * C) L) : ω ∈ good X α C := by
  intro s t hs hst ht1
  rcases hst.eq_or_lt with h | hst'
  · subst h
    simp [Real.zero_rpow hα.ne']
  set C' := (1 - loss α N) * C with hC'
  have hC'0 : 0 ≤ C' := mul_nonneg (by linarith) hC
  have test : ∀ m i j : ℕ, i ≤ j → j ≤ 2^m → j - i ≤ 2*N →
      dist (X ω (tick m i)) (X ω (tick m j)) ≤ C' * (tick m j - tick m i) ^ α :=
    fun m i j a b c => ht m m le_rfl i j a b c
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hd : 0 < t - s := by linarith
  have ex : ∃ m : ℕ, (N:ℝ) ≤ (t-s) * 2^m := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((N:ℝ)/(t-s)) (one_lt_two (α := ℝ))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hd] at hm
    linarith
  classical
  obtain ⟨m, hm, hm2⟩ : ∃ m : ℕ, (N:ℝ) ≤ (t-s) * 2^m ∧ (t-s) * 2^m < 2*N := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    have h0 : Nat.find ex ≠ 0 := by
      intro h
      have := Nat.find_spec ex
      rw [h] at this
      simp at this
      linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have := Nat.find_min ex (m := k) (by omega)
    rw [hk, pow_succ]
    push Not at this
    linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, 2^n ≤ 2*N ∧ N < 2^n := by
    refine ⟨Nat.log 2 (2*N), Nat.pow_log_le_self 2 (by omega), ?_⟩
    have := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (2*N)
    rw [pow_succ] at this
    omega
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn2; simp at hn2; omega
  set x : ℝ := ((1:ℝ)/N)^α with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : 2 * x < 1 := hl
  set q : ℝ := ((1:ℝ)/2^n)^α with hq
  have hq0 : 0 ≤ q := by positivity
  have hqx : q ≤ x := by
    apply Real.rpow_le_rpow (by positivity) _ hα.le
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hn2.le
  set D : ℝ := ((1:ℝ)/2^m)^α with hD
  have hD0 : 0 ≤ D := by positivity
  have hDx : D ≤ x * (t-s)^α := by
    rw [hx, ← Real.mul_rpow (by positivity) hd.le]
    apply Real.rpow_le_rpow (by positivity) _ hα.le
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- end chains
  have ends : ∀ a : ℕ → ℕ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (∀ k, a k ≤ 2^(m + n*k)) →
      (∀ k, |tick (m+n*k) (a k) - u| ≤ 1/2^(m+n*k)) →
      (∀ k, dist (X ω (tick (m+n*k) (a k))) (X ω (tick (m+n*(k+1)) (a (k+1)))) ≤ C' * (D * q^k)) →
      dist (X ω (tick m (a 0))) (X ω u) ≤ C' * D / (1 - x) := by
    intro a u hu0 hu1 hab habs hstep
    have sum : ∀ K, dist (X ω (tick m (a 0))) (X ω (tick (m+n*K) (a K))) * (1 - q) ≤ C' * D * (1 - q^K) := by
      intro K
      have h1 := dist_le_range_sum_dist (fun k => X ω (tick (m+n*k) (a k))) K
      simp only [mul_zero, add_zero] at h1
      have h2 : dist (X ω (tick m (a 0))) (X ω (tick (m+n*K) (a K))) ≤ ∑ k ∈ Finset.range K, C' * D * q^k := by
        refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
        rw [mul_assoc]; exact hstep k
      rw [← Finset.mul_sum] at h2
      have hq1 : q ≤ 1 := by linarith
      refine (mul_le_mul_of_nonneg_right h2 (by linarith)).trans_eq ?_
      rw [mul_assoc, geom_sum_mul_neg]
    have bound : ∀ K, dist (X ω (tick m (a 0))) (X ω (tick (m+n*K) (a K))) ≤ C' * D / (1 - x) := by
      intro K
      rw [le_div_iff₀ (by linarith)]
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) dist_nonneg) ((sum K).trans ?_)
      have : 0 ≤ q^K := by positivity
      nlinarith [mul_nonneg (mul_nonneg hC'0 hD0) this]
    have lim0 : Tendsto (fun K => (1:ℝ)/2^(m+n*K)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => m+n*K) atTop atTop := by
        apply tendsto_atTop_mono (fun K => ?_) tendsto_id
        have : K ≤ n*K := Nat.le_mul_of_pos_left K (Nat.pos_of_ne_zero hn0)
        simp only [id]; omega
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).comp h1
      simpa [Function.comp_def, div_pow] using h2
    have lim : Tendsto (fun K => X ω (tick (m+n*K) (a K))) atTop (𝓝 (X ω u)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hg : Tendsto (fun K => B * ((1:ℝ)/2^(m+n*K))^α) atTop (𝓝 0) := by
        have := (lim0.rpow_const (p := α) (Or.inr hα.le)).const_mul B
        simpa [Real.zero_rpow hα.ne'] using this
      refine squeeze_zero (fun _ => dist_nonneg) (fun K => ?_) hg
      set v := tick (m+n*K) (a K) with hv
      have v0 : 0 ≤ v := by rw [hv]; unfold tick; positivity
      have v1 : v ≤ 1 := by
        rw [hv]; unfold tick
        rw [div_le_one (by positivity)]
        exact_mod_cast hab K
      have hv' := habs K
      rcases le_total v u with h | h
      · refine (hω v u v0 h hu1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hα.le) hB)
        rw [abs_sub_comm] at hv'
        exact (le_abs_self _).trans hv'
      · rw [dist_comm]
        refine (hω u v hu0 h v1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hα.le) hB)
        exact (le_abs_self _).trans hv'
    exact le_of_tendsto' (tendsto_const_nhds.dist lim) bound
  have hDq : ∀ k, ((1:ℝ)/2^(m+n*k))^α = D * q^k := by
    intro k
    rw [hD, hq, ← Real.rpow_natCast (((1:ℝ)/2^n)^α), ← Real.rpow_mul (by positivity), mul_comm α,
      Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [pow_add, pow_mul, div_pow, one_pow, one_div_mul_one_div]
  have tk : ∀ k i : ℕ, tick (m+n*(k+1)) (i * 2^n) = tick (m+n*k) i := by
    intro k i
    unfold tick
    rw [Nat.mul_succ, ← add_assoc, pow_add _ (m+n*k)]
    push_cast
    rw [mul_div_mul_right _ _ (by positivity)]
  have p : ∀ k : ℕ, (0:ℝ) < 2^k := fun k => by positivity
  have step : ∀ k i j : ℕ, i ≤ j → j ≤ 2^(m+n*(k+1)) → j - i ≤ 2^n →
      tick (m+n*(k+1)) j - tick (m+n*(k+1)) i ≤ 1/2^(m+n*k) →
      dist (X ω (tick (m+n*(k+1)) i)) (X ω (tick (m+n*(k+1)) j)) ≤ C' * (D * q^k) := by
    intro k i j h1 h2 h3 h4
    refine (test _ i j h1 h2 (h3.trans hn1)).trans (mul_le_mul_of_nonneg_left ?_ hC'0)
    rw [← hDq]
    refine Real.rpow_le_rpow (sub_nonneg.2 ?_) h4 hα.le
    unfold tick; gcongr
  have pw : ∀ k, 2^(m+n*(k+1)) = 2^(m+n*k) * 2^n := by
    intro k; rw [← pow_add]; ring_nf
  have pwr : ∀ k, (2:ℝ)^(m+n*(k+1)) = 2^(m+n*k) * 2^n := fun k => by exact_mod_cast pw k
  set a : ℕ → ℕ := fun k => ⌈s * 2^(m+n*k)⌉₊ with ha
  set b : ℕ → ℕ := fun k => ⌊t * 2^(m+n*k)⌋₊ with hb
  have ht0 : 0 ≤ t := by linarith
  have a1 : ∀ k, s * 2^(m+n*k) ≤ a k := fun k => Nat.le_ceil _
  have a2 : ∀ k, (a k : ℝ) < s * 2^(m+n*k) + 1 := fun k => Nat.ceil_lt_add_one (mul_nonneg hs (p _).le)
  have b1 : ∀ k, (b k : ℝ) ≤ t * 2^(m+n*k) := fun k => Nat.floor_le (mul_nonneg ht0 (p _).le)
  have b2 : ∀ k, t * 2^(m+n*k) < b k + 1 := fun k => Nat.lt_floor_add_one _
  have aN : ∀ k, a k ≤ 2^(m+n*k) := by
    intro k
    apply Nat.ceil_le.2
    push_cast
    exact mul_le_of_le_one_left (p _).le (by linarith)
  have bN : ∀ k, b k ≤ 2^(m+n*k) := by
    intro k
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (p _).le ht1
  have L : dist (X ω (tick m (a 0))) (X ω s) ≤ C' * D / (1 - x) := by
    refine ends a s hs (by linarith) aN (fun k => ?_) (fun k => ?_)
    · unfold tick
      have e : (a k : ℝ)/2^(m+n*k) - s = ((a k : ℝ) - s * 2^(m+n*k))/2^(m+n*k) := by
        field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith [a1 k]) (p _).le)]
      exact div_le_div_of_nonneg_right (by linarith [a2 k]) (p _).le
    · have h1 : a (k+1) ≤ a k * 2^n := by
        apply Nat.ceil_le.2
        rw [pwr, ← mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_right (a1 k) (p _).le
      have h2 : a k * 2^n ≤ a (k+1) + 2^n := by
        have : (a k : ℝ) * 2^n ≤ a (k+1) + 2^n := by
          have h3 := a1 (k+1)
          rw [pwr, ← mul_assoc] at h3
          nlinarith [a2 k, p n]
        exact_mod_cast this
      rw [dist_comm, ← tk k (a k)]
      refine step k _ _ h1 ?_ (by omega) ?_
      · rw [pw]; exact Nat.mul_le_mul_right _ (aN k)
      · rw [tk]
        have h3 : s ≤ tick (m+n*(k+1)) (a (k+1)) := by
          unfold tick; rw [le_div_iff₀ (p _)]; exact a1 _
        have h4 : tick (m+n*k) (a k) ≤ s + 1/2^(m+n*k) := by
          unfold tick
          rw [div_le_iff₀ (p _), add_mul, one_div_mul_cancel (p _).ne']
          exact (a2 k).le
        linarith
  have R : dist (X ω (tick m (b 0))) (X ω t) ≤ C' * D / (1 - x) := by
    refine ends b t ht0 ht1 bN (fun k => ?_) (fun k => ?_)
    · unfold tick
      have e : (b k : ℝ)/2^(m+n*k) - t = -((t * 2^(m+n*k) - b k)/2^(m+n*k)) := by
        field_simp
        ring
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith [b1 k]) (p _).le)]
      exact div_le_div_of_nonneg_right (by linarith [b2 k]) (p _).le
    · have h1 : b k * 2^n ≤ b (k+1) := by
        apply Nat.le_floor
        rw [pwr, ← mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_right (b1 k) (p _).le
      have h2 : b (k+1) ≤ b k * 2^n + 2^n := by
        have : (b (k+1) : ℝ) ≤ b k * 2^n + 2^n := by
          have h3 := b1 (k+1)
          rw [pwr, ← mul_assoc] at h3
          nlinarith [b2 k, p n]
        exact_mod_cast this
      rw [← tk k (b k)]
      refine step k _ _ h1 (bN _) (by omega) ?_
      rw [tk]
      have h3 : tick (m+n*(k+1)) (b (k+1)) ≤ t := by
        unfold tick; rw [div_le_iff₀ (p _)]; exact b1 _
      have h4 : t - 1/2^(m+n*k) ≤ tick (m+n*k) (b k) := by
        unfold tick
        rw [le_div_iff₀ (p _), sub_mul, one_div_mul_cancel (p _).ne']
        linarith [b2 k]
      linarith
  have A1 := a1 0
  have A2 := a2 0
  have B1 := b1 0
  have B2 := b2 0
  simp only [mul_zero, add_zero] at A1 A2 B1 B2
  have hab : a 0 ≤ b 0 := by
    have : (a 0 : ℝ) ≤ b 0 := by nlinarith
    exact_mod_cast this
  have hab2 : b 0 - a 0 ≤ 2*N := by
    have : (b 0 : ℝ) ≤ a 0 + 2*N := by nlinarith
    have : b 0 ≤ a 0 + 2*N := by exact_mod_cast this
    omega
  have hb0 : b 0 ≤ 2^m := by simpa using bN 0
  have mid : dist (X ω (tick m (a 0))) (X ω (tick m (b 0))) ≤ C' * (t-s)^α := by
    refine (test m _ _ hab hb0 hab2).trans (mul_le_mul_of_nonneg_left ?_ hC'0)
    refine Real.rpow_le_rpow (sub_nonneg.2 (by unfold tick; gcongr)) ?_ hα.le
    have h3 : s ≤ tick m (a 0) := by unfold tick; rw [le_div_iff₀ (p _)]; exact A1
    have h4 : tick m (b 0) ≤ t := by unfold tick; rw [div_le_iff₀ (p _)]; exact B1
    linarith
  have tri := dist_triangle4 (X ω s) (X ω (tick m (a 0))) (X ω (tick m (b 0))) (X ω t)
  rw [dist_comm (X ω s) (X ω (tick m (a 0)))] at tri
  have E : C' * D / (1 - x) ≤ C' * (x * (t-s)^α) / (1-x) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDx hC'0) (by linarith)
  have fin : C' * (t-s)^α + 2 * (C' * (x * (t-s)^α) / (1-x)) ≤ C * (t-s)^α := by
    have e : C' * (t-s)^α + 2 * (C' * (x * (t-s)^α) / (1-x)) = (C * (t-s)^α) * ((1-2*x)*(1+x)/(1-x)) := by
      have : 1 - x ≠ 0 := by
        have : 0 < 1 - x := by linarith
        exact this.ne'
      have e2 : C' = (1 - 2*x) * C := rfl
      rw [e2]
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right (mul_nonneg hC (by positivity)) ?_
    rw [div_le_one (by linarith)]
    nlinarith
  linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_337325.main := by
  intro α hα _
  constructor
  · have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := α) (Or.inr hα.le)).const_mul 2
    rw [Real.zero_rpow hα.ne', mul_zero] at this
    exact this
  intro Ω M _ _ _ _ μ _ X hX hH N hN hl
  have mono : ∀ C L L', L ≤ L' → tests X α N C L' ⊆ tests X α N C L :=
    fun C L L' h ω hω m hm => hω m (hm.trans h)
  have meas : ∀ C L, MeasurableSet (tests X α N C L) := fun C L => (OMA_H_S.closed_tests X hX α C N L).measurableSet
  have sub : ∀ C : ℝ, 0 ≤ C → (⋂ L, tests X α N ((1 - loss α N) * C) L) ⊆ good X α C := by
    intro C hC ω hω
    obtain ⟨B, hB, hg⟩ := hH ω
    exact OMA_H_S.chain X α C B hα hC hB N hN hl ω hg (fun L => mem_iInter.1 hω L)
  have up : ∀ C : ℝ, 0 ≤ C → μ (good X α C)ᶜ ≤ ⨆ L, μ (tests X α N ((1 - loss α N) * C) L)ᶜ := by
    intro C hC
    have hm : Monotone (fun L => (tests X α N ((1 - loss α N) * C) L)ᶜ) :=
      fun L L' h => compl_subset_compl.2 (mono _ L L' h)
    rw [← hm.measure_iUnion, ← compl_iInter]
    exact measure_mono (compl_subset_compl.2 (sub C hC))
  refine ⟨fun C hC => ⟨?_, ?_, ?_, up C hC⟩, ?_⟩
  · have ha : Antitone (fun L => tests X α N ((1 - loss α N) * C) L) := fun L L' h => mono _ L L' h
    rw [← ha.measure_iInter (fun L => (meas _ L).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact measure_mono (sub C hC)
  · exact le_iInf fun L => measure_mono (OMA_H_S.good_sub X α C N L)
  · exact iSup_le fun L => measure_mono (compl_subset_compl.2 (OMA_H_S.good_sub X α C N L))
  · have mg : Monotone (fun C => good X α C) := by
      intro C C' h ω hω s t a b c
      exact (hω s t a b c).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by linarith) _))
    have T : Tendsto (fun C => μ (good X α C)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun C => (good X α C)ᶜ)
        (fun C => (OMA_H_S.closed_good X hX α C).measurableSet.compl.nullMeasurableSet)
        (fun C C' h => compl_subset_compl.2 (mg h)) ⟨0, measure_ne_top _ _⟩
      have e : (⋂ C, (good X α C)ᶜ) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro ω hω
        obtain ⟨B, _, hg⟩ := hH ω
        exact mem_iInter.1 hω B hg
      rw [e, measure_empty] at h
      exact h
    have c0 : 0 < 1 - loss α N := by linarith
    have T2 := T.comp (Tendsto.const_mul_atTop c0 tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds T2 (fun _ => zero_le) (fun C => ?_)
    exact iSup_le fun L => measure_mono (compl_subset_compl.2 (OMA_H_S.good_sub X α _ N L))
