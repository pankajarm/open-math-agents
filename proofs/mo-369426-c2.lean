import OMAStatements.S_mo_369426_c2
import Mathlib

/-!
# Proof of mo-369426-c2 (analytic p-adic functions taking algebraic values)

Source: https://mathoverflow.net/questions/369426 (joaopa; answer by Will Sawin)
Parent statement on main: statements/mo-369426.lean by @Aryan-Poonacha (PR #118808, blob 1577edf75e23)
Parent proof on main: proofs/mo-369426.lean by @DanielZagaynov (PR #120369, blob 6e2937b9d9ff; first and sole proof on main)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `parentPart`: Conjunct (1) preserving Question 1 (adapted from @DanielZagaynov,
   PR #120369).
2. Section `qpCounterexample`: Conjunct (2) settling Question 2 negatively via Will Sawin's
   uncountable-coset argument: pick `u in C_p \ Q_p` (a square root of `p`), show `Q_p` is
   uncountable (via Baire category) while `{y in C_p | IsAlgebraic Q y}` is countable, deduce
   existence of `b = t * u` avoiding `Q_p + Qbar`, and take the entire affine function `z -> z + b`.
-/

open Filter Topology Polynomial

namespace OMA.P_mo_369426_c2

section parentPart

private theorem m369_pow_le_prod {K : Type*} [NormedField K] (Y : K) (e : ℝ) (he : 0 ≤ e)
    (s : Multiset K) (h : ∀ b ∈ s, e ≤ ‖Y - b‖) :
    e ^ Multiset.card s ≤ ‖(s.map (fun b => Y - b)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    have h1 : e ≤ ‖Y - b‖ := h b (Multiset.mem_cons_self b s)
    have h2 := ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))
    calc e ^ Multiset.card s * e ≤ ‖(s.map (fun b => Y - b)).prod‖ * ‖Y - b‖ :=
          mul_le_mul h2 h1 he (norm_nonneg _)
      _ = ‖Y - b‖ * ‖(s.map (fun b => Y - b)).prod‖ := mul_comm _ _

private theorem m369_open_image (p : ℕ) [Fact p.Prime] (R : ENNReal)
    (f : PadicComplex p → PadicComplex p)
    (a : FormalMultilinearSeries (PadicComplex p) (PadicComplex p) (PadicComplex p))
    (hf : HasFPowerSeriesOnBall f a 0 R)
    (hnc : ∃ x ∈ Metric.eball (0 : PadicComplex p) R, ∃ y ∈ Metric.eball (0 : PadicComplex p) R,
      f x ≠ f y) :
    ∃ z0 ∈ Metric.eball (0 : PadicComplex p) R,
      f '' (Metric.eball (0 : PadicComplex p) R) ∈ 𝓝 (f z0) := by
  have hDopen : IsOpen (Metric.eball (0 : PadicComplex p) R) := Metric.isOpen_eball
  have h0 : (0 : PadicComplex p) ∈ Metric.eball (0 : PadicComplex p) R :=
    Metric.mem_eball_self hf.r_pos
  have hana0 : AnalyticAt (PadicComplex p) f 0 := hf.analyticAt_of_mem h0
  have hd : AnalyticAt (PadicComplex p) (deriv f) 0 := hana0.deriv
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h1 | h2
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := hnc
    have hcoef : ∀ n, 1 ≤ n → ∀ v : PadicComplex p, a n (fun _ => v) = 0 := by
      intro n hn v
      have e1 := hf.factorial_smul v n
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at e1
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e2 : iteratedDeriv (m + 1) f 0 = 0 := by
        rw [iteratedDeriv_succ']
        have e3 : iteratedDeriv m (deriv f) 0 =
            iteratedDeriv m (fun _ : PadicComplex p => (0 : PadicComplex p)) 0 :=
          Filter.EventuallyEq.iteratedDeriv_eq m h1
        rw [e3]
        simp
      rw [e2, smul_zero] at e1
      have hfac : ((m + 1).factorial : PadicComplex p) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
      rw [nsmul_eq_mul] at e1
      exact (mul_eq_zero.mp e1).resolve_left hfac
    have hconst : ∀ z ∈ Metric.eball (0 : PadicComplex p) R, f z = f 0 := by
      intro z hz
      have hs := hf.hasSum hz
      rw [zero_add] at hs
      have hs2 : HasSum (fun n => a n (fun _ => z)) (a 0 (fun _ => z)) := by
        apply hasSum_single 0
        intro n hn
        exact hcoef n (by omega) z
      rw [hs.unique hs2, hf.coeff_zero]
    exact hxy ((hconst x hx).trans (hconst y hy).symm)
  · have hev : ∀ᶠ z in 𝓝[≠] (0 : PadicComplex p),
        z ∈ Metric.eball (0 : PadicComplex p) R ∧ deriv f z ≠ 0 :=
      (eventually_nhdsWithin_of_eventually_nhds (hDopen.mem_nhds h0)).and h2
    obtain ⟨z0, hz0D, hz0d⟩ := hev.exists
    refine ⟨z0, hz0D, ?_⟩
    have hstrict := (hf.analyticAt_of_mem hz0D).hasStrictDerivAt
    have hmap := hstrict.map_nhds_eq hz0d
    rw [← hmap]
    exact image_mem_map (hDopen.mem_nhds hz0D)

private theorem m369_approx_alg (p : ℕ) [Fact p.Prime] (y : PadicAlgCl p) (e : ℝ) (he : 0 < e)
    (he1 : e ≤ 1) :
    ∃ v : PadicComplex p, IsAlgebraic ℚ v ∧ ‖(y : PadicComplex p) - v‖ < e := by
  set Y : PadicComplex p := (y : PadicComplex p) with hY
  have hint : IsIntegral ℚ_[p] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  set P := minpoly ℚ_[p] y with hP
  have hPm : P.Monic := minpoly.monic hint
  set d := P.natDegree with hd
  have hPY : aeval Y P = 0 := by
    rw [hY, PadicComplex.coe_eq, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  set B : ℝ := (1 + ‖Y‖) ^ d with hB
  have hBpos : 0 < B := by positivity
  set δ : ℝ := e ^ d / (2 * ((d : ℝ) + 1) * B) with hδ
  have hδpos : 0 < δ := by positivity
  have hr : ∀ i : ℕ, ∃ q : ℚ, ‖P.coeff i - (q : ℚ_[p])‖ < δ :=
    fun i => Padic.rat_dense p (P.coeff i) hδpos
  choose r hr using hr
  set S : ℚ[X] := ∑ i ∈ Finset.range d, C (r i) * X ^ i with hS
  have hSdeg : S.degree < d := by
    rw [hS, Finset.sum_range (fun i => C (r i) * X ^ i)]
    exact degree_sum_fin_lt _
  set Q : ℚ[X] := X ^ d + S with hQ
  have hQm : Q.Monic := monic_X_pow_add hSdeg
  have hQnat : Q.natDegree = d := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have h1 : aeval Y P = Y ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicComplex p) (P.coeff i) * Y ^ i := by
    conv_lhs => rw [hPm.as_sum]
    simp [map_add, map_sum, aeval_X_pow, aeval_C, map_mul]; rfl
  have h2 : aeval Y Q = Y ^ d +
      ∑ i ∈ Finset.range d, algebraMap ℚ (PadicComplex p) (r i) * Y ^ i := by
    simp [hQ, hS, map_add, map_sum, aeval_X_pow, aeval_C, map_mul]
  have hQY : aeval Y Q = ∑ i ∈ Finset.range d,
      (algebraMap ℚ_[p] (PadicComplex p) ((r i : ℚ_[p]) - P.coeff i)) * Y ^ i := by
    have h3 : aeval Y Q = aeval Y Q - aeval Y P := by rw [hPY, sub_zero]
    rw [h3, h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sub, map_ratCast, eq_ratCast (algebraMap ℚ (PadicComplex p)) (r i), sub_mul]
  have hnorm : ‖aeval Y Q‖ < e ^ d := by
    rw [hQY]
    have hle : ‖∑ i ∈ Finset.range d,
        (algebraMap ℚ_[p] (PadicComplex p) ((r i : ℚ_[p]) - P.coeff i)) * Y ^ i‖ ≤
        ∑ i ∈ Finset.range d, δ * B := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
      intro i hi
      rw [norm_mul, norm_pow, norm_algebraMap']
      have hri : ‖(r i : ℚ_[p]) - P.coeff i‖ ≤ δ := by
        rw [norm_sub_rev]; exact (hr i).le
      have hYi : ‖Y‖ ^ i ≤ B := by
        rw [hB]
        calc ‖Y‖ ^ i ≤ (1 + ‖Y‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
          _ ≤ (1 + ‖Y‖) ^ d := pow_le_pow_right₀ (by linarith [norm_nonneg Y])
              (Finset.mem_range.mp hi).le
      exact mul_le_mul hri hYi (by positivity) hδpos.le
    refine lt_of_le_of_lt hle ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
    have hep : 0 < e ^ d := by positivity
    have hdp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    rw [show (d : ℝ) * (e ^ d / (2 * ((d : ℝ) + 1) * B) * B) = e ^ d * ((d : ℝ) / (2 * ((d : ℝ) + 1)))
      by field_simp]
    have : (d : ℝ) / (2 * ((d : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc e ^ d * ((d : ℝ) / (2 * ((d : ℝ) + 1))) < e ^ d * 1 := mul_lt_mul_of_pos_left this hep
      _ = e ^ d := mul_one _
  set Q' : (PadicComplex p)[X] := Q.map (algebraMap ℚ (PadicComplex p)) with hQ'
  have hQ'm : Q'.Monic := hQm.map _
  have hsplit : Q'.Splits := IsAlgClosed.splits Q'
  have heval : Q'.eval Y = (Q'.roots.map (fun b => Y - b)).prod :=
    hsplit.eval_eq_prod_roots_of_monic hQ'm Y
  have hcard : Multiset.card Q'.roots ≤ d := by
    have := card_roots' Q'
    rwa [hQ', natDegree_map, hQnat] at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ b ∈ Q'.roots, e ≤ ‖Y - b‖ := by
    intro b hb
    have hb' : Q'.IsRoot b := isRoot_of_mem_roots hb
    have halg : IsAlgebraic ℚ b := by
      refine ⟨Q, hQm.ne_zero, ?_⟩
      rw [← eval_map_algebraMap]
      exact hb'
    exact hcon b halg
  have hlow := m369_pow_le_prod Y e he.le Q'.roots hall
  rw [← heval, hQ', eval_map_algebraMap] at hlow
  have hpow : e ^ d ≤ e ^ Multiset.card Q'.roots := pow_le_pow_of_le_one he.le he1 hcard
  linarith

private theorem m369_dense (p : ℕ) [Fact p.Prime] (w : PadicComplex p) (e : ℝ) (he : 0 < e) :
    ∃ v : PadicComplex p, IsAlgebraic ℚ v ∧ ‖w - v‖ < e := by
  obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)).exists_dist_lt w
    (half_pos he)
  obtain ⟨v, hv, hv2⟩ := m369_approx_alg p y (min (e / 2) 1) (by positivity) (min_le_right _ _)
  refine ⟨v, hv, ?_⟩
  have hy' : ‖w - (y : PadicComplex p)‖ < e / 2 := by rwa [← dist_eq_norm]
  have hv3 : ‖(y : PadicComplex p) - v‖ < e / 2 := lt_of_lt_of_le hv2 (min_le_left _ _)
  calc ‖w - v‖ = ‖(w - (y : PadicComplex p)) + ((y : PadicComplex p) - v)‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖w - (y : PadicComplex p)‖ + ‖(y : PadicComplex p) - v‖ := norm_add_le _ _
    _ < e / 2 + e / 2 := add_lt_add hy' hv3
    _ = e := by ring

theorem parent_main :
    ∀ (p : ℕ) [Fact p.Prime]
      (r : ℝ) (f : PadicComplex p → PadicComplex p)
      (a : FormalMultilinearSeries (PadicComplex p) (PadicComplex p) (PadicComplex p)),
      HasFPowerSeriesOnBall f a 0 (ENNReal.ofReal ((p : ℝ) ^ (-r))) →
      let D := Metric.ball (0 : PadicComplex p) ((p : ℝ) ^ (-r))
      (∃ x ∈ D, ∃ y ∈ D, f x ≠ f y) →
        ∃ z ∈ D, IsAlgebraic ℚ (f z) := by
  intro p _ r f a hf
  dsimp only
  intro hnc
  rw [← Metric.eball_ofReal] at hnc ⊢
  obtain ⟨z0, _, himg⟩ := m369_open_image p _ f a hf hnc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp himg
  obtain ⟨v, hv, hdist⟩ := m369_dense p (f z0) ε hε
  have hvmem : v ∈ Metric.ball (f z0) ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hdist
  obtain ⟨z, hz, hfz⟩ := hball hvmem
  exact ⟨z, hz, hfz ▸ hv⟩

end parentPart

section qpCounterexample

private lemma exists_not_mem_range_Qp (p : ℕ) [Fact p.Prime] :
    ∃ u : PadicComplex p, ∀ q : ℚ_[p], u ≠ algebraMap ℚ_[p] (PadicComplex p) q := by
  let P : (PadicComplex p)[X] := X ^ 2 - C (p : PadicComplex p)
  have hdeg : P.degree ≠ 0 := by
    have hnd : P.natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow 2
      · simp
    intro h0
    have := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hdeg
  have hu2 : u ^ 2 = (p : PadicComplex p) := sub_eq_zero.mp (by simpa [P] using hu)
  refine ⟨u, fun q hq => ?_⟩
  have hq2 : q ^ 2 = (p : ℚ_[p]) := by
    apply (algebraMap ℚ_[p] (PadicComplex p)).injective
    rw [map_pow, ← hq, hu2, map_natCast]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hq0 : q ≠ 0 := fun h => hp0 (by rw [← hq2, h, zero_pow (by norm_num)])
  have hnorm : ‖q‖ ^ 2 = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hq2, Padic.norm_p]
  rw [Padic.norm_eq_zpow_neg_valuation hq0] at hnorm
  have h1 : (p : ℝ) ^ (-2 * Padic.valuation q) = (p : ℝ) ^ (-1 : ℤ) := by
    rw [zpow_neg_one, ← hnorm]
    have : (-2 * Padic.valuation q : ℤ) = (-Padic.valuation q) * 2 := by ring
    rw [this, zpow_mul, zpow_two]
    ring
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h2 : (-2 * Padic.valuation q : ℤ) = -1 :=
    (zpow_right_strictMono₀ hp1).injective h1
  omega

private lemma uncountable_Qp (p : ℕ) [Fact p.Prime] : ¬ Countable ℚ_[p] := by
  intro hcnt
  have hopen : ∀ q : ℚ_[p], IsOpen ({q}ᶜ : Set ℚ_[p]) := fun _ => isClosed_singleton.isOpen_compl
  have hdense : ∀ q : ℚ_[p], Dense ({q}ᶜ : Set ℚ_[p]) := by
    intro q
    rw [Metric.dense_iff]
    intro x ε hε
    by_cases hxq : x = q
    · subst hxq
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp1)
      let y : ℚ_[p] := x + (p : ℚ_[p]) ^ k
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = (p : ℚ_[p]) ^ k := by dsimp only [y]; ring
        rw [hsub, norm_pow, Padic.norm_p]
        exact hk
      · intro hy
        have hpk0 : (p : ℚ_[p]) ^ k = 0 := by
          have : x + (p : ℚ_[p]) ^ k = x + 0 := by simpa [y] using hy
          exact add_left_cancel this
        exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpk0
    · exact ⟨x, Metric.mem_ball_self hε, hxq⟩
  have hd : Dense (⋂ q : ℚ_[p], ({q}ᶜ : Set ℚ_[p])) :=
    dense_iInter_of_isOpen hopen hdense
  have hempty : (⋂ q : ℚ_[p], ({q}ᶜ : Set ℚ_[p])) = ∅ := by
    ext x; simp
  rw [hempty] at hd
  have h0 : (0 : ℚ_[p]) ∈ closure (∅ : Set ℚ_[p]) := hd 0
  simp at h0

private lemma countable_isAlgebraic_Cp (p : ℕ) [Fact p.Prime] :
    Set.Countable {y : PadicComplex p | IsAlgebraic ℚ y} := by
  classical
  have _ : Countable ℚ[X] := by
    let enc : ℚ[X] → List ℚ := fun P => (List.range (P.natDegree + 1)).map P.coeff
    have henc : Function.Injective enc := by
      intro P Q h
      have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
        simpa [enc] using congrArg List.length h
      ext n
      by_cases hn : n < P.natDegree + 1
      · have h1 := congrArg (fun l => l[n]?) h
        have hn' : n < Q.natDegree + 1 := by omega
        simpa [enc, hn, hn'] using h1
      · have hP : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hQ : Q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hP, hQ]
    exact henc.countable
  have hsub : {y : PadicComplex p | IsAlgebraic ℚ y} ⊆
      ⋃ P : {P : ℚ[X] // P ≠ 0}, {y : PadicComplex p | aeval y P.1 = 0} := by
    rintro y ⟨P, hP0, hPy⟩
    exact Set.mem_iUnion.mpr ⟨⟨P, hP0⟩, hPy⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun P => ?_)
  have hPmap : (P.1.map (algebraMap ℚ (PadicComplex p))) ≠ 0 :=
    Polynomial.map_ne_zero P.2
  have hfin : ({y : PadicComplex p | aeval y P.1 = 0}).Finite := by
    have hsub2 : {y : PadicComplex p | aeval y P.1 = 0} ⊆
        (P.1.map (algebraMap ℚ (PadicComplex p))).roots.toFinset := by
      intro y hy
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPmap, IsRoot.def, ← eval₂_eq_eval_map]
      exact hy
    exact (Finset.finite_toSet _).subset hsub2
  exact hfin.countable

private lemma exists_shift_avoids_Qp_alg (p : ℕ) [Fact p.Prime] :
    ∃ b : PadicComplex p, ∀ q : ℚ_[p],
      ¬ IsAlgebraic ℚ (algebraMap ℚ_[p] (PadicComplex p) q + b) := by
  obtain ⟨u, hu⟩ := exists_not_mem_range_Qp p
  by_contra hall
  push Not at hall
  have hchoice : ∀ t : ℚ_[p], ∃ q : ℚ_[p],
      IsAlgebraic ℚ (algebraMap ℚ_[p] (PadicComplex p) q +
        algebraMap ℚ_[p] (PadicComplex p) t * u) := fun t => hall (algebraMap ℚ_[p] (PadicComplex p) t * u)
  choose q hq using hchoice
  let A : Set (PadicComplex p) := {y | IsAlgebraic ℚ y}
  let Φ : ℚ_[p] → A := fun t =>
    ⟨algebraMap ℚ_[p] (PadicComplex p) (q t) + algebraMap ℚ_[p] (PadicComplex p) t * u, hq t⟩
  have hΦ_inj : Function.Injective Φ := by
    intro t₁ t₂ h
    have hval : algebraMap ℚ_[p] (PadicComplex p) (q t₁) +
        algebraMap ℚ_[p] (PadicComplex p) t₁ * u =
        algebraMap ℚ_[p] (PadicComplex p) (q t₂) +
        algebraMap ℚ_[p] (PadicComplex p) t₂ * u := congrArg Subtype.val h
    by_contra hne
    have hsub : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have hmul : algebraMap ℚ_[p] (PadicComplex p) (t₁ - t₂) * u =
        algebraMap ℚ_[p] (PadicComplex p) (q t₂ - q t₁) := by
      rw [map_sub, map_sub]
      linear_combination hval
    have hne_alg : algebraMap ℚ_[p] (PadicComplex p) (t₁ - t₂) ≠ 0 := by
      intro h0
      exact hsub ((map_eq_zero_iff (algebraMap ℚ_[p] (PadicComplex p))
        (algebraMap ℚ_[p] (PadicComplex p)).injective).mp h0)
    have hu_eq : u = algebraMap ℚ_[p] (PadicComplex p) ((q t₂ - q t₁) / (t₁ - t₂)) := by
      rw [map_div₀]
      exact (eq_div_iff hne_alg).mpr (by rw [mul_comm]; exact hmul)
    exact hu ((q t₂ - q t₁) / (t₁ - t₂)) hu_eq
  have hA_cnt : Countable A := (countable_isAlgebraic_Cp p).to_subtype
  exact uncountable_Qp p (Function.Injective.countable hΦ_inj)

theorem qp_counterexample_main (p : ℕ) [Fact p.Prime] :
    ∃ (f : PadicComplex p → PadicComplex p)
      (a : FormalMultilinearSeries (PadicComplex p) (PadicComplex p) (PadicComplex p)),
      HasFPowerSeriesOnBall f a 0 ⊤ ∧
      ∀ r : ℝ,
        let D := Metric.ball (0 : PadicComplex p) ((p : ℝ) ^ (-r))
        HasFPowerSeriesOnBall f a 0 (ENNReal.ofReal ((p : ℝ) ^ (-r))) ∧
        (∃ x ∈ D, ∃ y ∈ D, f x ≠ f y) ∧
        ¬ ∃ z ∈ D, (∃ q : ℚ_[p], z = algebraMap ℚ_[p] (PadicComplex p) q) ∧
          IsAlgebraic ℚ (f z) := by
  obtain ⟨b, hb⟩ := exists_shift_avoids_Qp_alg p
  let f : PadicComplex p → PadicComplex p := fun z => z + b
  have h_id := (ContinuousLinearMap.id (PadicComplex p) (PadicComplex p)).hasFPowerSeriesOnBall
    (0 : PadicComplex p)
  have h_const := hasFPowerSeriesOnBall_const (𝕜 := PadicComplex p) (E := PadicComplex p)
    (c := b) (e := (0 : PadicComplex p))
  have hf_entire := h_id.add h_const
  refine ⟨f, _, hf_entire, fun r => ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hrad_pos : 0 < (p : ℝ) ^ (-r) := Real.rpow_pos_of_pos hp_pos (-r)
  refine ⟨hf_entire.mono (ENNReal.ofReal_pos.mpr hrad_pos) le_top, ?_, ?_⟩
  · have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hrad_pos (inv_lt_one_of_one_lt₀ hp1)
    let z₁ : PadicComplex p := algebraMap ℚ_[p] (PadicComplex p) ((p : ℚ_[p]) ^ k)
    have h0D : (0 : PadicComplex p) ∈ Metric.ball (0 : PadicComplex p) ((p : ℝ) ^ (-r)) :=
      Metric.mem_ball_self hrad_pos
    have hz₁D : z₁ ∈ Metric.ball (0 : PadicComplex p) ((p : ℝ) ^ (-r)) := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [z₁]
      rw [norm_algebraMap', norm_pow, Padic.norm_p]
      exact hk
    have hz₁_ne : z₁ ≠ 0 := by
      dsimp only [z₁]
      intro h0
      have hpk0 : (p : ℚ_[p]) ^ k = 0 :=
        (map_eq_zero_iff (algebraMap ℚ_[p] (PadicComplex p))
          (algebraMap ℚ_[p] (PadicComplex p)).injective).mp h0
      exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hpk0
    refine ⟨0, h0D, z₁, hz₁D, fun heq => hz₁_ne ?_⟩
    have : (0 : PadicComplex p) + b = z₁ + b := heq
    exact (add_right_cancel this).symm
  · rintro ⟨z, _, ⟨q, rfl⟩, halg⟩
    exact hb q halg

end qpCounterexample

end OMA.P_mo_369426_c2

theorem OMA.solution : type_of% @OMA.S_mo_369426_c2.main :=
  ⟨OMA.P_mo_369426_c2.parent_main, OMA.P_mo_369426_c2.qp_counterexample_main⟩
