import OMAStatements.S_mo_430368_c2

open OMA.S_mo_430368_c2
open Module
open scoped TensorProduct

namespace RegulatorDescent

noncomputable section

/-- Apply a functional splitting the ground field in the first tensor factor.
This also works when the étale cover is not Galois. -/
private lemma descend (F L : Type) [Field F] [Field L] [Algebra F L] (u : KOne L) :
    Matches F u ↔ ∃! v : KOne F, restrictK F L v = u := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : L) ≠ 0)
    have he := congrArg (fun t : L ⊗[F] L =>
      TensorProduct.lid F L (TensorProduct.map f (LinearMap.id : L →ₗ[F] L) t)) h
    change TensorProduct.lid F L (TensorProduct.map f LinearMap.id ((u : L) ⊗ₜ[F] (1 : L))) =
      TensorProduct.lid F L (TensorProduct.map f LinearMap.id ((1 : L) ⊗ₜ[F] (u : L))) at he
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, hf,
      Algebra.smul_def, map_one, one_mul, mul_one] at he
    have hz : f (u : L) ≠ 0 := by
      intro e
      exact u.ne_zero (he.symm.trans (by rw [e, map_zero]))
    refine ⟨Units.mk0 _ hz, Units.ext he, ?_⟩
    intro v hv
    apply Units.ext
    apply (algebraMap F L).injective
    exact (congrArg (fun w : KOne L => (w : L)) hv).trans he.symm
  · rintro ⟨v, rfl, _⟩
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (R := F) (A := L) (B := L) (v : F)

variable {L : Type} [Field L] [CharZero L] [FiniteDimensional ℚ L]

private lemma degree_ne (L : Type) [Field L] [CharZero L] [FiniteDimensional ℚ L] :
    (finrank ℚ L : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr finrank_pos.ne'

private lemma compatible (L : Type) [Field L] [CharZero L] [FiniteDimensional ℚ L] :
    Compatible (normalized (L := L)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    have hn (a : KOne L) : (Algebra.norm ℚ (a : L) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
    simp only [normalized, Units.val_mul, map_mul, Rat.cast_mul, Real.log_abs,
      Real.log_mul (hn u) (hn v), add_div]
  · intro q
    change Real.log |(Algebra.norm ℚ (algebraMap ℚ L (q : ℚ)) : ℝ)| / (finrank ℚ L : ℝ) = _
    rw [Algebra.norm_algebraMap, Rat.cast_pow, Real.log_abs, Real.log_pow,
      mul_div_cancel_left₀ _ (degree_ne L), Real.log_abs]
  · intro σ u
    change Real.log |(Algebra.norm ℚ (σ (u : L)) : ℝ)| / (finrank ℚ L : ℝ) = _
    rw [Algebra.norm_eq_of_algEquiv]
    rfl

omit [FiniteDimensional ℚ L] in
private lemma restriction {F : Type} [Field F] [CharZero F] [FiniteDimensional ℚ F]
    [Algebra F L] [FiniteDimensional F L] (u : KOne F) :
    normalized (restrictK F L u) = normalized u := by
  have hd : (finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  change Real.log |(Algebra.norm ℚ (algebraMap F L (u : F)) : ℝ)| / (finrank ℚ L : ℝ) = _
  rw [← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow, Rat.cast_pow,
    Real.log_abs, Real.log_pow, ← finrank_mul_finrank ℚ F L, Nat.cast_mul,
    div_mul_eq_div_div_swap, mul_div_cancel_left₀ _ hd]
  exact congrArg (fun x => x / (finrank ℚ F : ℝ)) (Real.log_abs _).symm

/-- The group norm is the product of all conjugates on the Galois cover. -/
private lemma norm_product [IsGalois ℚ L] (u : KOne L) :
    restrictK ℚ L (Units.map (Algebra.norm ℚ) u) =
      ∏ σ : L ≃ₐ[ℚ] L, conjugate σ u := by
  apply Units.ext
  rw [Units.coe_prod]
  exact Algebra.norm_eq_prod_automorphisms ℚ (u : L)

private lemma uniqueness [IsGalois ℚ L] (r : KOne L → ℝ) (hr : Compatible r) :
    r = normalized := by
  classical
  funext u
  have hprod (s : Finset (L ≃ₐ[ℚ] L)) :
      r (∏ σ ∈ s, conjugate σ u) = (s.card : ℝ) * r u := by
    induction s using Finset.induction_on with
    | empty =>
      have h := hr.1 1 1
      rw [one_mul] at h
      have h0 : r 1 = 0 := (left_eq_add).mp h
      simp [h0]
    | @insert σ s hs ih =>
      rw [Finset.prod_insert hs, hr.1, hr.2.2, ih, Finset.card_insert_of_notMem hs,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  have h := hprod Finset.univ
  rw [← norm_product, hr.2.1, Finset.card_univ, Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank] at h
  exact (eq_div_iff (degree_ne L)).mpr ((mul_comm _ _).trans h.symm)

/-- The scalar form is the average of the archimedean log vector. -/
private lemma average (u : KOne L) :
    normalized u = (∑ τ : L →ₐ[ℚ] ℂ, component u τ) / (finrank ℚ L : ℝ) := by
  have hp := congrArg (fun z : ℂ => ‖z‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ (u : L))
  change ‖(Algebra.norm ℚ (u : L) : ℂ)‖ = ‖∏ τ : L →ₐ[ℚ] ℂ, τ (u : L)‖ at hp
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, norm_prod] at hp
  unfold normalized component
  rw [hp, Real.log_prod]
  exact fun τ _ => norm_ne_zero_iff.mpr ((map_ne_zero τ).mpr u.ne_zero)

omit [FiniteDimensional ℚ L] in
/-- Restriction to the classes of positive integers already forces every term. -/
private lemma term_eq {r : KOne L → ℝ} (hr : Compatible r) (s : ℂ) (n : ℕ) :
    term r s n = 1 / (↑(n + 1 : ℕ) : ℂ) ^ s := by
  have hn : (↑(n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [term, hr.2.1, positiveClass, Units.val_mk0, Rat.cast_natCast, Real.log_abs,
    Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,
    Complex.exp_neg, Complex.cpow_def_of_ne_zero hn, one_div]

section Eta
omit [FiniteDimensional ℚ L]

variable {r : KOne L → ℝ}

private lemma exponent (hr : Compatible r) (s : ℂ) (n : ℕ) :
    term r s n = (↑(n + 1 : ℕ) : ℂ) ^ (-s) := by
  rw [term_eq hr, Complex.cpow_neg, one_div]

private lemma domain (hr : Compatible r) (s : ℂ) : Summable (term r s) ↔ 1 < s.re := by
  rw [← Complex.summable_one_div_nat_cpow, ← summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℂ) ^ s) 1]
  exact summable_congr (term_eq hr s)

private lemma double (hr : Compatible r) (s : ℂ) (n : ℕ) :
    term r s (2 * n + 1) = term r s 1 * term r s n := by
  rw [exponent hr, exponent hr, exponent hr,
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, Nat.cast_mul]
  exact Complex.natCast_mul_natCast_cpow 2 (n + 1) (-s)

private lemma factor_ne (hr : Compatible r) {s : ℂ} (hs : s.re ≠ 1) : factor r s ≠ 0 := by
  intro h
  have he := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp h)
  change ‖(1 : ℂ)‖ = ‖(2 : ℂ) * term r s 1‖ at he
  rw [norm_one, norm_mul, Complex.norm_two, term_eq hr, norm_div, norm_one,
    Complex.norm_natCast_cpow_of_pos (by decide : 0 < 1 + 1)] at he
  have h' : (1 : ℝ) = 2 * (1 / (2 : ℝ) ^ s.re) := by norm_num at he ⊢; exact he
  have hpos : (2 : ℝ) ^ s.re ≠ 0 := by positivity
  rw [← mul_div_assoc, mul_one, eq_div_iff hpos, one_mul] at h'
  exact hs ((Real.rpow_right_inj (show (0 : ℝ) < 2 by norm_num) (by norm_num)).mp
    (h'.trans (Real.rpow_one _).symm))

private lemma agrees (hr : Compatible r) {s : ℂ} (hs : 1 < s.re) :
    continued r s = ∑' n, term r s n := by
  have hm := (domain hr s).mpr hs
  have he : Summable (fun n : ℕ => term r s (2 * n)) :=
    hm.comp_injective (i := fun n : ℕ => 2 * n) (by intro a b h; dsimp at h; omega)
  have ho : Summable (fun n : ℕ => term r s (2 * n + 1)) :=
    hm.comp_injective (i := fun n : ℕ => 2 * n + 1) (by intro a b h; dsimp at h; omega)
  have htotal := tsum_even_add_odd (f := term r s) he ho
  have hodd : (∑' n : ℕ, term r s (2 * n + 1)) = term r s 1 * ∑' n, term r s n := by
    rw [← tsum_mul_left]
    exact tsum_congr (double hr s)
  rw [continued, div_eq_iff (factor_ne hr hs.ne'), factor]
  unfold pair
  rw [he.tsum_sub ho]
  linear_combination htotal - 2 * hodd

/-- Uniform estimate on bounded parts of a right half-plane, by differentiating x^(-s)
in the real variable along the unit interval between the consecutive bases. -/
private lemma pair_bound (hr : Compatible r) (n : ℕ) {a M : ℝ} (ha : 0 < a)
    {s : ℂ} (hs : a ≤ s.re) (hM : ‖s‖ ≤ M) :
    ‖pair r s n‖ ≤ M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1) := by
  let b : ℝ := ↑(2 * n + 1 : ℕ)
  have hb : 1 ≤ b := by
    dsimp [b]
    exact_mod_cast (show 1 ≤ 2 * n + 1 by omega)
  have hsn : -s ≠ 0 := by
    rw [neg_ne_zero]
    intro e
    have : 0 < s.re := ha.trans_le hs
    simp [e] at this
  have hder (x : ℝ) (hx : x ∈ Set.Icc b (b + 1)) :
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
        (-s * (x : ℂ) ^ (-s - 1)) (Set.Icc b (b + 1)) x :=
    (hasDerivAt_ofReal_cpow_const (show x ≠ 0 from (zero_lt_one.trans_le (hb.trans hx.1)).ne')
      hsn).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Set.Ico b (b + 1)) :
      ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1) := by
    have hx1 := hb.trans hx.1
    have hx0 := zero_lt_one.trans_le hx1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    refine mul_le_mul hM ?_ (Real.rpow_nonneg hx0.le _) ((norm_nonneg _).trans hM)
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (show -s.re - 1 ≤ -a - 1 by linarith)).trans ?_
    apply (Real.rpow_le_rpow_iff_of_neg hx0 (by positivity) (by linarith : -a - 1 < 0)).mpr
    exact le_trans (Nat.cast_le.mpr (show n + 1 ≤ 2 * n + 1 by omega)) hx.1
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hder hbound (b + 1)
    (Set.right_mem_Icc.mpr (by linarith))
  rw [add_sub_cancel_left, mul_one, norm_sub_rev] at h
  rw [pair, exponent hr, exponent hr]
  simpa only [b, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private lemma majorant {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Summable (fun n : ℕ => M * (↑(n + 1 : ℕ) : ℝ) ^ (-a - 1)) := by
  exact ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (show -a - 1 < -1 by linarith))).mul_left M

private lemma summable_pair (hr : Compatible r) {s : ℂ} (hs : 0 < s.re) :
    Summable (pair r s) :=
  (majorant hs ‖s‖).of_norm_bounded (fun n => pair_bound hr n hs le_rfl le_rfl)

private lemma entireTerm (r : KOne L → ℝ) (n : ℕ) :
    Differentiable ℂ (fun s => term r s n) := by
  unfold term
  exact ((differentiable_const _).mul differentiable_id).neg.cexp

private lemma numerator (hr : Compatible r) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z => ∑' n, pair r z n) s := by
  let U : Set ℂ := {z | s.re / 2 < z.re} ∩ {z | ‖z‖ < ‖s‖ + 1}
  have hopen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hm : s ∈ U := ⟨half_lt_self hs, show ‖s‖ < ‖s‖ + 1 by linarith⟩
  have ha := half_pos hs
  have hd : DifferentiableOn ℂ (fun z => ∑' n, pair r z n) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (F := fun n z => pair r z n)
      (majorant ha (‖s‖ + 1)) _ hopen
    · exact fun n z hz => pair_bound hr n ha hz.1.le hz.2.le
    · intro n
      exact ((entireTerm r (2 * n)).sub (entireTerm r (2 * n + 1))).differentiableOn
  exact hd.analyticOnNhd hopen s hm

private lemma denominator (r : KOne L → ℝ) (s : ℂ) : AnalyticAt ℂ (factor r) s := by
  have hd : Differentiable ℂ (factor r) :=
    (differentiable_const _).sub ((differentiable_const _).mul (entireTerm r 1))
  exact hd.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ _)

private lemma meromorphic (hr : Compatible r) :
    MeromorphicOn (continued r) {s : ℂ | 0 < s.re} :=
  fun s hs => (numerator hr hs).meromorphicAt.div (denominator r s).meromorphicAt

private lemma analytic (hr : Compatible r) {s : ℂ} (hs : 0 < s.re) (h : factor r s ≠ 0) :
    AnalyticAt ℂ (continued r) s :=
  (numerator hr hs).div (denominator r s) h

private lemma positiveNumerator (hr : Compatible r) {x : ℝ} (hp : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ (∑' n, pair r (x : ℂ) n) = y := by
  let t (n : ℕ) : ℝ := (↑(n + 1 : ℕ) : ℝ) ^ (-x)
  have hterm (n : ℕ) : term r (x : ℂ) n = (t n : ℂ) := by
    rw [exponent hr, show (t n : ℂ) = _ from Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)) (-x),
      Complex.ofReal_neg, Complex.ofReal_natCast]
  let g (n : ℕ) := t (2 * n) - t (2 * n + 1)
  have hpair : pair r (x : ℂ) = (fun n => (g n : ℂ)) := by
    funext n
    simp only [pair, g, hterm, Complex.ofReal_sub]
  have hg (n : ℕ) : 0 < g n :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (by positivity)
      (Nat.cast_lt.mpr (by omega)) (neg_lt_zero.mpr hp))
  have hm := summable_pair hr (s := (x : ℂ)) hp
  rw [hpair, Complex.summable_ofReal] at hm
  have hsum := hm.tsum_pos (fun n => (hg n).le) 0 (hg 0)
  exact ⟨_, hsum, by rw [hpair, Complex.ofReal_tsum]⟩

/-- The continued value on the real strip is strictly negative, even though
every original summand is positive. -/
private lemma negative (hr : Compatible r) {x : ℝ} (hp : 0 < x) (hl : x < 1) :
    ∃ y : ℝ, y < 0 ∧ continued r (x : ℂ) = y := by
  let t (n : ℕ) : ℝ := (↑(n + 1 : ℕ) : ℝ) ^ (-x)
  have hterm (n : ℕ) : term r (x : ℂ) n = (t n : ℂ) := by
    rw [exponent hr, show (t n : ℂ) = _ from Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)) (-x),
      Complex.ofReal_neg, Complex.ofReal_natCast]
  obtain ⟨a, ha, he⟩ := positiveNumerator hr hp
  have hd : 1 - (2 : ℝ) * t 1 < 0 := by
    have h : (2 : ℝ) ^ x < 2 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hl
    have e : t 1 = ((2 : ℝ) ^ x)⁻¹ := by
      dsimp [t]
      norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [e, ← div_eq_mul_inv, sub_neg, one_lt_div (by positivity)]
    exact h
  refine ⟨a / (1 - 2 * t 1), div_neg_of_pos_of_neg ha hd, ?_⟩
  rw [continued, he, factor, hterm, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]

open Filter Topology

/-- The denominator has a simple zero at 1 with derivative log 2. -/
private lemma simple (hr : Compatible r) :
    factor r 1 = 0 ∧ HasDerivAt (factor r) (Real.log 2 : ℂ) 1 := by
  let c : ℂ := r (restrictK ℚ L (positiveClass 1))
  have hc : c = (Real.log 2 : ℂ) := by
    dsimp [c]
    rw [hr.2.1, positiveClass, Units.val_mk0, Rat.cast_natCast, Real.log_abs]
    norm_num
  have ht : term r 1 1 = 1 / 2 := by
    rw [term_eq hr]
    norm_num
  have h := ((((hasDerivAt_id' (1 : ℂ)).const_mul c).neg.cexp).const_mul 2).const_sub 1
  change HasDerivAt (factor r) (-(2 * (term r 1 1 * -(c * 1)))) 1 at h
  constructor
  · rw [factor, ht]
    norm_num
  · rw [ht, hc] at h
    convert h using 1
    ring

private lemma pole (hr : Compatible r) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - 1) * continued r s) (𝓝[≠] 1) (𝓝 c) := by
  let g (s : ℂ) := ∑' n, pair r s n
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have hg : g 1 ≠ 0 := by
    obtain ⟨a, ha, h⟩ := positiveNumerator hr (x := 1) zero_lt_one
    rw [Complex.ofReal_one] at h
    exact h.trans_ne (Complex.ofReal_ne_zero.mpr ha.ne')
  refine ⟨g 1 / (Real.log 2 : ℂ), div_ne_zero hg hlog, ?_⟩
  have hcont : ContinuousAt g 1 := (numerator hr (s := 1) (by simp)).continuousAt
  have h := (hcont.continuousWithinAt (s := ({1} : Set ℂ)ᶜ)).tendsto.div
    (simple hr).2.tendsto_slope hlog
  apply h.congr'
  filter_upwards with s
  change g s / slope (factor r) 1 s = (s - 1) * (g s / factor r s)
  rw [slope_def_field, (simple hr).1, sub_zero, div_div_eq_mul_div,
    mul_comm (g s), mul_div_assoc]

end Eta

end

end RegulatorDescent

open RegulatorDescent

theorem OMA.solution : type_of% @OMA.S_mo_430368_c2.main := by
  constructor
  · intro F E _ _ _ _ _ _ _ _
    exact ⟨descend F E, restriction⟩
  intro E _ _ _
  refine ⟨compatible E, average, ?_, ?_⟩
  · intro _ r hr
    exact uniqueness r hr
  intro r hr
  refine ⟨domain hr, ?_, fun _ hs => summable_pair hr hs, ?_, meromorphic hr,
    ?_, pole hr, fun _ hp hl => negative hr hp hl⟩
  · intro s hs
    rw [agrees hr hs]
    exact ⟨((domain hr s).mpr hs).hasSum, tsum_congr (term_eq hr s)⟩
  · have ht : term r = term (normalized (L := ℚ)) := by
      funext s n
      rw [term_eq hr, term_eq (compatible ℚ)]
    funext s
    simp only [continued, pair, factor, ht]
  · intro s hs h
    exact analytic hr hs (h.elim (factor_ne hr) id)
