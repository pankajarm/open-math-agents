import OMAStatements.S_mo_362189
import Mathlib

namespace P362189
open UnitAddTorus Filter Topology OMA.S_mo_362189

lemma dense_sample (d : ℕ) : DenseRange (samplePoint (d := d)) := by
  have hg : DenseRange (fun q : ℚ => ((q : ℝ) : AddCircle (1 : ℝ))) := by
    have h1 : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    have h2 : DenseRange (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
      (QuotientAddGroup.mk_surjective).denseRange
    exact h2.comp h1 (AddCircle.continuous_mk' 1)
  have := DenseRange.piMap (f := fun (_ : Fin d) => fun q : ℚ => ((q : ℝ) : AddCircle (1 : ℝ)))
    (fun _ => hg)
  exact this

lemma coeff_apply (q : ℚ × ℚ) : coefficient q = ⟨(q.1 : ℝ), (q.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [coefficient]

lemma rat_approx (η : ℝ) (hη : 0 < η) :
    ∃ r : ℂ → ℚ × ℚ, r 0 = 0 ∧ ∀ z, ‖coefficient (r z) - z‖ < η := by
  have h : ∀ z : ℂ, ∃ q : ℚ × ℚ, ‖coefficient q - z‖ < η := by
    intro z
    obtain ⟨p, hp⟩ := exists_rat_btwn (show z.re - η / 2 < z.re + η / 2 by linarith)
    obtain ⟨q, hq⟩ := exists_rat_btwn (show z.im - η / 2 < z.im + η / 2 by linarith)
    refine ⟨(p, q), ?_⟩
    calc ‖coefficient (p, q) - z‖ ≤ |(coefficient (p, q) - z).re| + |(coefficient (p, q) - z).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ < η / 2 + η / 2 := by
          rw [coeff_apply]
          simp only [Complex.sub_re, Complex.sub_im]
          apply add_lt_add <;> rw [abs_lt] <;> constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
      _ = η := by ring
  choose r hr using h
  refine ⟨fun z => if z = 0 then 0 else r z, by simp, ?_⟩
  intro z
  by_cases hz : z = 0
  · subst hz
    have : coefficient (0 : ℚ × ℚ) = 0 := by rw [coeff_apply]; apply Complex.ext <;> simp
    simp [this, hη]
  · simp [hz, hr]

lemma trig_dense {d : ℕ} (φ : C(UnitAddTorus (Fin d), ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ a : (Fin d → ℤ) →₀ ℚ × ℚ, ‖trig a - φ‖ < ε := by
  have hmem : φ ∈ (Submodule.span ℂ (Set.range (mFourier (d := Fin d)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  have hmem' : φ ∈ closure ((Submodule.span ℂ (Set.range (mFourier (d := Fin d))) :
      Set C(UnitAddTorus (Fin d), ℂ))) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  obtain ⟨g, hg, hgφ⟩ := Metric.mem_closure_iff.mp hmem' (ε / 2) (by linarith)
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := mFourier (d := Fin d))).mp hg
  set N := c.support.card
  obtain ⟨r, hr0, hr⟩ := rat_approx (ε / 2 / (N + 1)) (by positivity)
  refine ⟨c.mapRange r hr0, ?_⟩
  have htrig : trig (c.mapRange r hr0) = c.sum fun j z => coefficient (r z) • mFourier j := by
    unfold trig
    rw [Finsupp.sum_mapRange_index]
    intro j
    have : coefficient (0 : ℚ × ℚ) = 0 := by rw [coeff_apply]; apply Complex.ext <;> simp
    rw [this]; ext x; simp
  have hdiff : trig (c.mapRange r hr0) - (c.sum fun j z => z • mFourier j) =
      ∑ j ∈ c.support, (coefficient (r (c j)) - c j) • mFourier j := by
    rw [htrig]; simp only [Finsupp.sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x; simp [sub_mul]
  have hb : ‖trig (c.mapRange r hr0) - (c.sum fun j z => z • mFourier j)‖ ≤ N * (ε / 2 / (N + 1)) := by
    rw [hdiff]
    calc _ ≤ ∑ j ∈ c.support, ‖(coefficient (r (c j)) - c j) • mFourier j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ c.support, ε / 2 / (N + 1) := by
          apply Finset.sum_le_sum; intro j _
          rw [norm_smul, mFourier_norm, mul_one]; exact (hr _).le
      _ = _ := by simp [N]
  have hN : (N : ℝ) * (ε / 2 / (N + 1)) < ε / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  rw [dist_comm, dist_eq_norm] at hgφ
  calc ‖trig (c.mapRange r hr0) - φ‖ ≤ ‖trig (c.mapRange r hr0) - (c.sum fun j z => z • mFourier j)‖
        + ‖(c.sum fun j z => z • mFourier j) - φ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma partition {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ∃ (S : Finset (Fin d → ℚ)) (φ : S → C(UnitAddTorus (Fin d), ℝ)),
      (∀ y x, 0 ≤ φ y x) ∧ (∀ x, ∑ y, φ y x = 1) ∧
      (∀ y x, φ y x ≠ 0 → dist x (samplePoint (y : Fin d → ℚ)) < r) := by
  obtain ⟨t, -, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := UnitAddTorus (Fin d))) (half_pos hr)
  have hq : ∀ x : UnitAddTorus (Fin d), ∃ y, dist x (samplePoint y) < r / 2 :=
    fun x => Metric.denseRange_iff.mp (dense_sample d) x _ (half_pos hr)
  choose q hq using hq
  let S := htf.toFinset.image q
  have hU : (Set.univ : Set (UnitAddTorus (Fin d))) ⊆
      ⋃ y : S, Metric.ball (samplePoint (y : Fin d → ℚ)) r := by
    intro z _
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ z))
    refine Set.mem_iUnion.mpr ⟨⟨q x, Finset.mem_image.mpr ⟨x, htf.mem_toFinset.mpr hx, rfl⟩⟩, ?_⟩
    rw [Metric.mem_ball] at hzx ⊢
    calc dist z (samplePoint (q x)) ≤ dist z x + dist x (samplePoint (q x)) := dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add hzx (hq x)
      _ = r := by ring
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ _
    (fun y => Metric.isOpen_ball) hU
  refine ⟨S, fun y => f y, fun y x => f.nonneg y x, fun x => ?_, fun y x hx => ?_⟩
  · have := f.sum_eq_one (Set.mem_univ x)
    rwa [finsum_eq_sum_of_fintype] at this
  · exact Metric.mem_ball.mp (hf y (subset_tsupport _ hx))

end P362189

open UnitAddTorus Filter Topology OMA.S_mo_362189 in
theorem OMA.solution : type_of% @OMA.S_mo_362189.main := by
  intro d
  have hA := fun n : ℕ => P362189.partition (d := d) (1 / ((n : ℝ) + 1)) (by positivity)
  choose S φ hφ0 hφ1 hφ2 using hA
  let ψ : ∀ n, S n → C(UnitAddTorus (Fin d), ℂ) := fun n y =>
    ⟨fun x => ((φ n y x : ℝ) : ℂ), by fun_prop⟩
  let ε : ℕ → ℝ := fun n => 1 / (((n : ℝ) + 1) * ((S n).card + 1))
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hB := fun n (y : S n) => P362189.trig_dense (ψ n y) (ε n) (hε n)
  choose w hw using hB
  let B : ℕ → ℕ := fun k => Finset.univ.sup fun y : S k =>
    (w k y).support.sup fun j => Finset.univ.sup fun i => (j i).natAbs
  refine ⟨S, w, fun n => (Finset.range (n + 1)).sup B, ?_, ?_, ?_⟩
  · intro m n hmn
    apply Finset.sup_mono
    intro k; simp only [Finset.mem_range]; omega
  · intro n y j hj i
    calc (j i).natAbs ≤ Finset.univ.sup fun i => (j i).natAbs :=
          Finset.le_sup (f := fun i => (j i).natAbs) (Finset.mem_univ i)
      _ ≤ (w n y).support.sup fun j => Finset.univ.sup fun i => (j i).natAbs :=
          Finset.le_sup (f := fun j => Finset.univ.sup fun i => (j i).natAbs) hj
      _ ≤ B n := Finset.le_sup (f := fun y : S n =>
          (w n y).support.sup fun j => Finset.univ.sup fun i => (j i).natAbs) (Finset.mem_univ y)
      _ ≤ _ := Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  · intro f
    rw [Metric.tendsto_atTop]
    intro e he
    have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.mp huc (e / 3) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (3 * ‖f‖ / e))
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (le_max_left _ _).trans_lt hN
      rw [div_lt_iff₀ hδ] at this; nlinarith
    have h2 : ‖f‖ / ((n : ℝ) + 1) < e / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      have := (le_max_right _ _).trans_lt hN
      rw [div_lt_iff₀ he] at this; nlinarith [norm_nonneg f]
    have hcard : ((S n).card : ℝ) * ε n ≤ 1 / ((n : ℝ) + 1) := by
      simp only [ε]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [dist_eq_norm]
    have key : ∀ x, ‖(∑ y : S n, f (samplePoint (y : Fin d → ℚ)) • trig (w n y) - f) x‖ ≤
        ‖f‖ / ((n : ℝ) + 1) + e / 3 := by
      intro x
      have hsum : ∑ y : S n, φ n y x = 1 := hφ1 n x
      have hsumc : ∑ y : S n, ψ n y x = 1 := by
        simp only [ψ, ContinuousMap.coe_mk]; exact_mod_cast hsum
      have hid : (∑ y : S n, f (samplePoint (y : Fin d → ℚ)) • trig (w n y) - f) x =
          ∑ y : S n, f (samplePoint (y : Fin d → ℚ)) * (trig (w n y) x - ψ n y x) +
          ∑ y : S n, (ψ n y x) * (f (samplePoint (y : Fin d → ℚ)) - f x) := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.smul_apply, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        calc _ = ∑ y : S n, f (samplePoint (y : Fin d → ℚ)) * trig (w n y) x -
              f x * ∑ y : S n, ψ n y x := by rw [hsumc, mul_one]
          _ = _ := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
      rw [hid]
      calc _ ≤ ‖∑ y : S n, f (samplePoint (y : Fin d → ℚ)) * (trig (w n y) x - ψ n y x)‖ +
            ‖∑ y : S n, (ψ n y x) * (f (samplePoint (y : Fin d → ℚ)) - f x)‖ := norm_add_le _ _
        _ ≤ ∑ y : S n, ‖f‖ * ε n + ∑ y : S n, φ n y x * (e / 3) := by
          gcongr
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [norm_mul]
            gcongr
            · exact f.norm_coe_le_norm _
            · have := (trig (w n y) - ψ n y).norm_coe_le_norm x
              rw [ContinuousMap.sub_apply] at this
              exact this.trans (hw n y).le
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            rw [norm_mul]
            have hψ : ‖ψ n y x‖ = φ n y x := by
              simp only [ψ, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
              exact abs_of_nonneg (hφ0 n y x)
            rw [hψ]
            by_cases h0 : φ n y x = 0
            · rw [h0]; simp
            · gcongr
              · exact hφ0 n y x
              have := hfδ (show dist (samplePoint (y : Fin d → ℚ)) x < δ by
                rw [dist_comm]; exact (hφ2 n y x h0).trans h1)
              rw [dist_eq_norm] at this; exact this.le
        _ = ‖f‖ * ((S n).card * ε n) + e / 3 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul]; ring
        _ ≤ ‖f‖ * (1 / ((n : ℝ) + 1)) + e / 3 := by gcongr
        _ = ‖f‖ / ((n : ℝ) + 1) + e / 3 := by ring
    calc _ ≤ ‖f‖ / ((n : ℝ) + 1) + e / 3 := (ContinuousMap.norm_le _ (by positivity)).mpr key
      _ < e := by linarith

