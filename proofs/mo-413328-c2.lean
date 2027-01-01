import OMAStatements.S_mo_413328_c2
import Mathlib

namespace ExpInj
open OMA.S_mo_413328_c2 Filter Topology
open scoped ContDiff

/-! ### The line -/

/-- Integral of exp(lam s) over [0, tau]. -/
noncomputable def J (lam tau : ℝ) : ℝ := ∫ s in (0:ℝ)..tau, Real.exp (lam * s)

lemma J_deriv (lam t : ℝ) : HasDerivAt (J lam) (Real.exp (lam * t)) t := by
  have hc : Continuous (fun s : ℝ => Real.exp (lam * s)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma J_mono (lam : ℝ) : StrictMono (J lam) :=
  strictMono_of_deriv_pos fun t => by rw [(J_deriv lam t).deriv]; exact Real.exp_pos _

lemma J_zero (lam : ℝ) : J lam 0 = 0 := by simp [J]

lemma J_pos (lam : ℝ) : 0 < J lam 1 := by
  have := J_mono lam (show (0:ℝ) < 1 by norm_num)
  rwa [J_zero] at this

section line
variable {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (hs : HasCompactSupport V)
include hV hs

lemma unique {u v : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (hv : ∀ t, HasDerivAt v (V (v t)) t)
    (t₀ : ℝ) (h : u t₀ = v t₀) : u = v := by
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  exact ODE_solution_unique_univ (v := fun _ => V) (s := fun _ => Set.univ) (K := C) (t₀ := t₀)
    (fun _ => hC.lipschitzOnWith) (fun t => ⟨hu t, trivial⟩) (fun t => ⟨hv t, trivial⟩) h

lemma const_of_zero {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (t₀ : ℝ) (h : V (u t₀) = 0) :
    ∀ t, u t = u t₀ := by
  have := unique hV hs hu (v := fun _ => u t₀) (fun t => by
    simp only [h]; exact hasDerivAt_const t _) t₀ rfl
  intro t; exact congrFun this t

lemma ne_zero {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) (t : ℝ) :
    V (u t) ≠ 0 := by
  intro h
  have := const_of_zero hV hs hu t h 0
  rw [this] at h0; exact h0 h

omit hs in
lemma cont {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) : Continuous u :=
  continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt

lemma sign {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) :
    (∀ t, 0 < V (u t)) ∨ (∀ t, V (u t) < 0) := by
  have hc : Continuous (fun t => V (u t)) := hV.continuous.comp (cont hV hu)
  have key : ∀ s t, V (u s) < 0 → 0 < V (u t) → False := by
    intro s t h1 h2
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨s, h1.le⟩ ⟨t, h2.le⟩
    exact ne_zero hV hs hu h0 r hr
  rcases lt_or_gt_of_ne h0 with h | h
  · exact Or.inr fun t => lt_of_le_of_ne (not_lt.mp fun h2 => key 0 t h h2) (ne_zero hV hs hu h0 t)
  · exact Or.inl fun t =>
      lt_of_le_of_ne (not_lt.mp fun h2 => key t 0 h2 h) (ne_zero hV hs hu h0 t).symm

lemma injective {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) :
    Function.Injective u := by
  rcases sign hV hs hu h0 with h | h
  · exact (strictMono_of_deriv_pos fun t => by rw [(hu t).deriv]; exact h t).injective
  · exact (strictAnti_of_deriv_neg fun t => by rw [(hu t).deriv]; exact h t).injective

/-- A nonconstant solution converges. -/
lemma converges {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) :
    ∃ z, Tendsto u atTop (𝓝 z) := by
  have hb : Set.range u ⊆ tsupport V := by
    rintro _ ⟨t, rfl⟩
    exact subset_tsupport _ (ne_zero hV hs hu h0 t)
  have hbd := hs.isCompact.isBounded.subset hb
  rcases sign hV hs hu h0 with h | h
  · exact ⟨_, tendsto_atTop_ciSup
      (strictMono_of_deriv_pos fun t => by rw [(hu t).deriv]; exact h t).monotone hbd.bddAbove⟩
  · exact ⟨_, tendsto_atTop_ciInf
      (strictAnti_of_deriv_neg fun t => by rw [(hu t).deriv]; exact h t).antitone hbd.bddBelow⟩

/-- V along a solution: the ratio over a time step s is exp of an intermediate value of V' times s. -/
lemma step {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) (t s : ℝ)
    (hs0 : 0 ≤ s) : ∃ r, t ≤ r ∧ V (u (t + s)) / V (u t) = Real.exp (deriv V (u r) * s) := by
  rcases hs0.eq_or_lt with rfl | hpos
  · exact ⟨t, le_rfl, by simp [ne_zero hV hs hu h0 t]⟩
  have hl : ∀ r, HasDerivAt (fun r => Real.log (V (u r))) (deriv V (u r)) r := by
    intro r
    have h1 := (hV.differentiable (by norm_num) (u r)).hasDerivAt.comp r (hu r)
    have h2 := h1.log (ne_zero hV hs hu h0 r)
    have h3 : deriv V (u r) * V (u r) / V (u r) = deriv V (u r) :=
      mul_div_cancel_right₀ _ (ne_zero hV hs hu h0 r)
    have h4 : HasDerivAt (fun r => Real.log (V (u r))) (deriv V (u r) * V (u r) / V (u r)) r := h2
    rwa [h3] at h4
  obtain ⟨r, hr, he⟩ := exists_hasDerivAt_eq_slope (fun r => Real.log (V (u r)))
    (fun r => deriv V (u r)) (show t < t + s by linarith)
    (fun r _ => (hl r).continuousAt.continuousWithinAt) (fun r _ => hl r)
  refine ⟨r, hr.1.le, ?_⟩
  have hq : 0 < V (u (t + s)) / V (u t) := by
    rcases sign hV hs hu h0 with h | h
    · exact div_pos (h _) (h _)
    · exact div_pos_of_neg_of_neg (h _) (h _)
  rw [he, add_sub_cancel_left, div_mul_cancel₀ _ hpos.ne', ← Real.log_div (ne_zero hV hs hu h0 _)
    (ne_zero hV hs hu h0 _), Real.exp_log hq]

/-- Asymptotics of a nonconstant solution. -/
lemma asymp {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) :
    ∃ lam : ℝ, (∀ s, 0 ≤ s → Tendsto (fun t => V (u (t + s)) / V (u t)) atTop
        (𝓝 (Real.exp (lam * s)))) ∧
      ∀ tau, 0 ≤ tau → Tendsto (fun t => (u (t + tau) - u t) / V (u t)) atTop (𝓝 (J lam tau)) := by
  obtain ⟨z, hz⟩ := converges hV hs hu h0
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport hs (by norm_num)
  have hdc : Continuous (deriv V) := hV.continuous_deriv (by norm_num)
  have hA : ∀ s, 0 ≤ s → Tendsto (fun t => V (u (t + s)) / V (u t)) atTop
        (𝓝 (Real.exp (deriv V z * s))) := by
    intro s hs0
    choose r hr1 hr2 using fun t => step hV hs hu h0 t s hs0
    simp only [hr2]
    have h1 : Tendsto r atTop atTop := tendsto_atTop_mono hr1 tendsto_id
    exact (Real.continuous_exp.tendsto _).comp
      (((hdc.tendsto z).comp (hz.comp h1)).mul_const s)
  refine ⟨deriv V z, hA, fun tau ht => ?_⟩
  have hI : ∀ t, (u (t + tau) - u t) / V (u t) = ∫ s in (0:ℝ)..tau, V (u (t + s)) / V (u t) := by
    intro t
    have hd : ∀ s ∈ Set.uIcc 0 tau, HasDerivAt (fun s => u (t + s) / V (u t))
        (V (u (t + s)) / V (u t)) s := by
      intro s _
      exact ((hu (t + s)).comp_const_add t s).div_const _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, add_zero, sub_div]
    exact (((hV.continuous.comp (cont hV hu)).comp (by fun_prop : Continuous fun s : ℝ => t + s)).div_const
      _).intervalIntegrable _ _
  simp only [hI]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => Real.exp (C * tau)) ?_ ?_ (by simp) ?_
  · exact Eventually.of_forall fun t => (((hV.continuous.comp (cont hV hu)).comp
      (by fun_prop : Continuous fun s : ℝ => t + s)).div_const _).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun s hs' => ?_
    rw [Set.uIoc_of_le ht] at hs'
    obtain ⟨r, -, hr⟩ := step hV hs hu h0 t s hs'.1.le
    rw [hr, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have h1 : deriv V (u r) ≤ C := (le_abs_self _).trans (norm_deriv_le_of_lipschitz hC)
    calc deriv V (u r) * s ≤ C * s := mul_le_mul_of_nonneg_right h1 hs'.1.le
      _ ≤ C * tau := mul_le_mul_of_nonneg_left hs'.2 C.2
  · refine Eventually.of_forall fun s hs' => ?_
    rw [Set.uIoc_of_le ht] at hs'
    exact hA s hs'.1.le

/-- Normalized displacement: it depends on the time-one map and the two starting points only. -/
lemma ratio {u : ℝ → ℝ} (hu : ∀ t, HasDerivAt u (V (u t)) t) (h0 : V (u 0) ≠ 0) :
    ∃ lam : ℝ,
      Tendsto (fun n : ℕ => (u (n + 1 + 1) - u (n + 1)) / (u (n + 1) - u n)) atTop
        (𝓝 (Real.exp lam)) ∧
      ∀ tau, 0 ≤ tau → Tendsto (fun n : ℕ => (u (n + tau) - u n) / (u (n + 1) - u n)) atTop
        (𝓝 (J lam tau / J lam 1)) := by
  obtain ⟨lam, h1, h2⟩ := asymp hV hs hu h0
  have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hc1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ hc
  have hJ := (J_pos lam).ne'
  have hne : ∀ t, V (u t) ≠ 0 := ne_zero hV hs hu h0
  refine ⟨lam, ?_, fun tau ht => ?_⟩
  · have a := ((h2 1 zero_le_one).comp hc1).mul ((h1 1 zero_le_one).comp hc)
    have b := a.div ((h2 1 zero_le_one).comp hc) hJ
    rw [mul_one, mul_div_cancel_left₀ _ hJ] at b
    refine b.congr fun n => ?_
    have e1 := hne n
    have e2 := hne (n + 1)
    simp only [Function.comp_apply, Pi.div_apply]
    by_cases hz : u (n + 1) - u n = 0
    · simp [hz]
    · field_simp
  · have b := ((h2 tau ht).comp hc).div ((h2 1 zero_le_one).comp hc) hJ
    refine b.congr fun n => ?_
    have e1 := hne n
    simp only [Function.comp_apply, Pi.div_apply]
    exact div_div_div_cancel_right₀ e1 _ _

end line

lemma flow_add {V : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (hs : HasCompactSupport V) {phi : ℝ → ℝ → ℝ}
    (h : IsFlow V phi) (x t : ℝ) : phi (t + 1) x = phi 1 (phi t x) := by
  have := unique hV hs (u := fun s => phi (t + s) x) (v := fun s => phi s (phi t x))
    (fun s => ((h x).2 (t + s)).comp_const_add t s) (fun s => (h (phi t x)).2 s) 0
    (by simp [(h (phi t x)).1])
  exact congrFun this 1

lemma flow_nat {V W : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hsV : HasCompactSupport V) (hsW : HasCompactSupport W) {phi psi : ℝ → ℝ → ℝ}
    (h1 : IsFlow V phi) (h2 : IsFlow W psi) (he : phi 1 = psi 1) (x a b : ℝ)
    (h : phi a x = psi b x) (n : ℕ) : phi (n + a) x = psi (n + b) x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    push_cast
    rw [show (n : ℝ) + 1 + a = n + a + 1 by ring, show (n : ℝ) + 1 + b = n + b + 1 by ring,
      flow_add hV hsV h1, flow_add hW hsW h2, ih, he]

/-- Where V is zero, so is W. -/
lemma zero_imp {V W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) (hV : ContDiff ℝ 1 V)
    (hsV : HasCompactSupport V) (hsW : HasCompactSupport W) {phi psi : ℝ → ℝ → ℝ}
    (h1 : IsFlow V phi) (h2 : IsFlow W psi) (he : phi 1 = psi 1) (x : ℝ) (hx : V x = 0) :
    W x = 0 := by
  by_contra hne
  have a := const_of_zero hV hsV (h1 x).2 0 (by rw [(h1 x).1]; exact hx) 1
  have b : psi 1 x = psi 0 x := by rw [← he, a, (h1 x).1, (h2 x).1]
  have := injective hW hsW (h2 x).2 (by rw [(h2 x).1]; exact hne) b
  norm_num at this

lemma line {V W : ℝ → ℝ} (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hsV : HasCompactSupport V) (hsW : HasCompactSupport W) {phi psi : ℝ → ℝ → ℝ}
    (h1 : IsFlow V phi) (h2 : IsFlow W psi) (he : phi 1 = psi 1) : V = W := by
  funext x
  by_cases hx : V x = 0
  · rw [hx, zero_imp hW hV hsV hsW h1 h2 he x hx]
  have hx' : W x ≠ 0 := fun h => hx (zero_imp hV hW hsW hsV h2 h1 he.symm x h)
  have p0 : V (phi 0 x) ≠ 0 := by rwa [(h1 x).1]
  have q0 : W (psi 0 x) ≠ 0 := by rwa [(h2 x).1]
  obtain ⟨l, l1, l2⟩ := ratio hV hsV (h1 x).2 p0
  obtain ⟨m, m1, m2⟩ := ratio hW hsW (h2 x).2 q0
  have hn0 : ∀ n : ℕ, phi n x = psi n x := fun n => by
    simpa using flow_nat hV hW hsV hsW h1 h2 he x 0 0 (by rw [(h1 x).1, (h2 x).1]) n
  have hn1 : ∀ n : ℕ, phi (n + 1) x = psi (n + 1) x := fun n => by exact_mod_cast hn0 (n + 1)
  have hn2 : ∀ n : ℕ, phi (n + 1 + 1) x = psi (n + 1 + 1) x := fun n => by
    exact_mod_cast hn0 (n + 1 + 1)
  have hlm : l = m := by
    apply Real.exp_injective
    refine tendsto_nhds_unique l1 (m1.congr fun n => ?_)
    rw [hn0, hn1, hn2]
  subst hlm
  -- the two solutions agree on [0, 1]
  have hagree : ∀ tau ∈ Set.Icc (0:ℝ) 1, phi tau x = psi tau x := by
    intro tau ht
    have hmem : phi tau x ∈ Set.uIcc (psi 0 x) (psi 1 x) := by
      rw [(h2 x).1, ← he]
      nth_rewrite 1 [← (h1 x).1]
      rcases sign hV hsV (h1 x).2 p0 with h | h
      · have hm := (strictMono_of_deriv_pos fun t => by rw [((h1 x).2 t).deriv]; exact h t).monotone
        exact Set.mem_uIcc.mpr (Or.inl ⟨hm ht.1, hm ht.2⟩)
      · have hm := (strictAnti_of_deriv_neg fun t => by rw [((h1 x).2 t).deriv]; exact h t).antitone
        exact Set.mem_uIcc.mpr (Or.inr ⟨hm ht.2, hm ht.1⟩)
    obtain ⟨sig, hsig, hsig2⟩ := intermediate_value_uIcc (cont hW (h2 x).2).continuousOn hmem
    rw [Set.uIcc_of_le zero_le_one] at hsig
    have h3 := flow_nat hV hW hsV hsW h1 h2 he x tau sig hsig2.symm
    have h4 : J l tau / J l 1 = J l sig / J l 1 := by
      refine tendsto_nhds_unique (l2 tau ht.1) ((m2 sig hsig.1).congr fun n => ?_)
      rw [hn0, hn1, h3]
    have h5 : tau = sig := (J_mono l).injective ((div_left_inj' (J_pos l).ne').mp h4)
    exact hsig2.symm.trans (by rw [h5])
  have d1 : HasDerivWithinAt (fun s => phi s x) (V x) (Set.Icc 0 1) 0 := by
    have := (h1 x).2 0; rw [(h1 x).1] at this; exact this.hasDerivWithinAt
  have d2 : HasDerivWithinAt (fun s => phi s x) (W x) (Set.Icc 0 1) 0 := by
    have := (h2 x).2 0; rw [(h2 x).1] at this
    exact this.hasDerivWithinAt.congr hagree (hagree 0 (by simp))
  exact (uniqueDiffOn_Icc zero_lt_one 0 (by simp)).eq_deriv _ d1 d2

/-! ### The plane -/

/-- The twist about c with angle function theta: rotate y about c by the angle theta(|y - c|^2). -/
noncomputable def twist (c : ℂ) (theta : ℝ → ℝ) (y : ℂ) : ℂ :=
  c + Complex.exp ((theta (Complex.normSq (y - c)) : ℂ) * Complex.I) * (y - c)

lemma twist_normSq (c : ℂ) (theta : ℝ → ℝ) (y : ℂ) :
    Complex.normSq (twist c theta y - c) = Complex.normSq (y - c) := by
  unfold twist
  rw [add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  ring

lemma twist_twist (c : ℂ) (a b : ℝ → ℝ) (y : ℂ) :
    twist c a (twist c b y) = twist c (fun r => a r + b r) y := by
  conv_lhs => rw [twist, twist_normSq]
  rw [twist, add_sub_cancel_left, twist, ← mul_assoc, ← Complex.exp_add]
  push_cast
  rw [add_mul]

lemma twist_zero (c : ℂ) (theta : ℝ → ℝ) (y : ℂ) (h : theta (Complex.normSq (y - c)) = 0) :
    twist c theta y = y := by
  simp [twist, h]

lemma normSq_contDiff : ContDiff ℝ ∞ Complex.normSq := by
  have : (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 := by
    funext z; exact Complex.normSq_eq_norm_sq z
  rw [this]; exact contDiff_norm_sq ℝ

lemma twist_contDiff (c : ℂ) (theta : ℝ → ℝ) (ht : ContDiff ℝ ∞ theta) :
    ContDiff ℝ ∞ (twist c theta) := by
  have h1 : ContDiff ℝ ∞ (fun y : ℂ => (theta (Complex.normSq (y - c)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (ht.comp (normSq_contDiff.comp (contDiff_id.sub contDiff_const)))
  exact contDiff_const.add (((h1.mul contDiff_const).cexp).mul (contDiff_id.sub contDiff_const))

/-- Cutoff: 1 for r ≤ R, 0 for r ≥ R + 1. -/
noncomputable def cut (R r : ℝ) : ℝ := Real.smoothTransition (R + 1 - r)

lemma cut_one {R r : ℝ} (h : r ≤ R) : cut R r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_zero {R r : ℝ} (h : R + 1 ≤ r) : cut R r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_contDiff (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The rotation field, cut off outside the disc of radius 10. -/
noncomputable def V₀ (z : ℂ) : ℂ :=
  ((2 * Real.pi * cut 100 (Complex.normSq z) : ℝ) : ℂ) * Complex.I * z

/-- The flow of V₀. -/
noncomputable def phi₀ (t : ℝ) (z : ℂ) : ℂ :=
  twist 0 (fun r => 2 * Real.pi * cut 100 r * t) z

lemma V₀_contDiff : ContDiff ℝ ∞ V₀ := by
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => ((2 * Real.pi * cut 100 (Complex.normSq z) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((cut_contDiff 100).comp normSq_contDiff))
  exact (h1.mul contDiff_const).mul contDiff_id

lemma phi₀_normSq (t : ℝ) (z : ℂ) : Complex.normSq (phi₀ t z) = Complex.normSq z := by
  have := twist_normSq 0 (fun r => 2 * Real.pi * cut 100 r * t) z
  rw [sub_zero, sub_zero] at this
  exact this

lemma phi₀_flow : IsFlow V₀ phi₀ := by
  intro z
  refine ⟨twist_zero _ _ _ (by simp), fun t => ?_⟩
  set w : ℝ := 2 * Real.pi * cut 100 (Complex.normSq z) with hw
  have e : ∀ s, phi₀ s z = Complex.exp (((w * s : ℝ) : ℂ) * Complex.I) * z := by
    intro s; simp [phi₀, twist, hw]
  have h1 : HasDerivAt (fun s : ℝ => ((w * s : ℝ) : ℂ)) (w : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul w).ofReal_comp
    simpa using this
  have h2 := ((h1.mul_const Complex.I).cexp).mul_const z
  have hV : V₀ (phi₀ t z) = Complex.exp (((w * t : ℝ) : ℂ) * Complex.I) * (w * Complex.I) * z := by
    unfold V₀
    rw [phi₀_normSq, ← hw, e t]; ring
  rw [hV]
  simp only [e]
  exact h2

/-- On the disc of radius 10 the time-one map of V₀ is the identity. -/
lemma phi₀_one {z : ℂ} (h : Complex.normSq z ≤ 100) : phi₀ 1 z = z := by
  unfold phi₀ twist
  simp only [sub_zero, zero_add, cut_one h, mul_one]
  rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, one_mul]

/-- The half turn about 3, cut off: a diffeomorphism supported in a small disc about 3. -/
noncomputable def H : ℂ → ℂ := twist 3 (fun r => Real.pi * cut 1 r)

/-- Its inverse. -/
noncomputable def K : ℂ → ℂ := twist 3 (fun r => -(Real.pi * cut 1 r))

lemma H_K (y : ℂ) : H (K y) = y := by
  unfold H K; rw [twist_twist]; exact twist_zero _ _ _ (by simp)

lemma K_H (y : ℂ) : K (H y) = y := by
  unfold H K; rw [twist_twist]; exact twist_zero _ _ _ (by simp)

lemma H_contDiff : ContDiff ℝ ∞ H := twist_contDiff _ _ (contDiff_const.mul (cut_contDiff 1))

lemma K_contDiff : ContDiff ℝ ∞ K := twist_contDiff _ _ (contDiff_const.mul (cut_contDiff 1)).neg

lemma H_far {y : ℂ} (h : 2 ≤ Complex.normSq (y - 3)) : H y = y :=
  twist_zero _ _ _ (by rw [cut_zero (by linarith), mul_zero])

lemma K_far {y : ℂ} (h : 2 ≤ Complex.normSq (y - 3)) : K y = y :=
  twist_zero _ _ _ (by rw [cut_zero (by linarith), mul_zero, neg_zero])

lemma near {y : ℂ} (h : Complex.normSq (y - 3) ≤ 2) : Complex.normSq y ≤ 100 := by
  rw [Complex.normSq_apply] at h ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at h
  nlinarith [sq_nonneg (y.re - 6), sq_nonneg y.im, sq_nonneg (y.re - 3)]

/-- The conjugated field H_* V₀. -/
noncomputable def W₀ (y : ℂ) : ℂ := fderiv ℝ H (K y) (V₀ (K y))

noncomputable def psi₀ (t : ℝ) (y : ℂ) : ℂ := H (phi₀ t (K y))

lemma psi₀_flow : IsFlow W₀ psi₀ := by
  intro y
  refine ⟨by unfold psi₀; rw [(phi₀_flow _).1, H_K], fun t => ?_⟩
  have h1 := (phi₀_flow (K y)).2 t
  have h2 := (H_contDiff.differentiable (by simp) (phi₀ t (K y))).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  have : W₀ (psi₀ t y) = fderiv ℝ H (phi₀ t (K y)) (V₀ (phi₀ t (K y))) := by
    unfold W₀ psi₀; rw [K_H]
  rw [this]; exact h3

lemma W₀_contDiff : ContDiff ℝ ∞ W₀ :=
  ((H_contDiff.fderiv_right (m := ∞) (by simp)).comp K_contDiff).clm_apply
    (V₀_contDiff.comp K_contDiff)

lemma V₀_far {z : ℂ} (h : 101 ≤ Complex.normSq z) : V₀ z = 0 := by
  unfold V₀; rw [cut_zero (by linarith)]; simp

lemma far_normSq {z : ℂ} (h : z ∉ Metric.closedBall (0:ℂ) 11) : 101 ≤ Complex.normSq z := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at h
  rw [Complex.normSq_eq_norm_sq]; nlinarith

lemma same_time_one : phi₀ 1 = psi₀ 1 := by
  funext y
  unfold psi₀
  by_cases h : 2 ≤ Complex.normSq (y - 3)
  · rw [K_far h]
    by_cases h2 : Complex.normSq y ≤ 100
    · rw [phi₀_one h2, H_far h]
    · rw [H_far]
      by_contra h3
      have := near (not_le.mp h3).le
      rw [phi₀_normSq] at this
      exact h2 this
  · have h1 := (not_le.mp h).le
    have h2 : Complex.normSq (K y) ≤ 100 := near (by unfold K; rwa [twist_normSq])
    rw [phi₀_one h2, H_K, phi₀_one (near h1)]

lemma differ : V₀ ≠ W₀ := by
  intro h
  have h1 := congrFun h 3
  have hK : K 3 = 3 := by simp [K, twist]
  have hH : H =ᶠ[𝓝 3] fun y => 6 - y := by
    filter_upwards [Metric.ball_mem_nhds (3:ℂ) one_pos] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have : Complex.normSq (y - 3) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (y - 3)]
    unfold H twist
    beta_reduce
    rw [cut_one this, mul_one, Complex.exp_pi_mul_I]; ring
  have hD : fderiv ℝ H 3 (V₀ 3) = -V₀ 3 := by
    rw [hH.fderiv_eq]
    have : HasFDerivAt (fun y : ℂ => 6 - y) (-(ContinuousLinearMap.id ℝ ℂ)) 3 :=
      (hasFDerivAt_id (𝕜 := ℝ) (3:ℂ)).const_sub 6
    rw [this.fderiv]; simp
  unfold W₀ at h1
  rw [hK, hD] at h1
  have h2 : V₀ 3 = 0 := self_eq_neg.mp h1
  unfold V₀ at h2
  rw [cut_one (by norm_num [Complex.normSq_apply])] at h2
  simp [Real.pi_ne_zero] at h2

end ExpInj

theorem OMA.solution : type_of% @OMA.S_mo_413328_c2.main := by
  refine ⟨fun V W hV hW hsV hsW phi psi h1 h2 he => ExpInj.line hV hW hsV hsW h1 h2 he, ?_⟩
  refine ⟨ExpInj.V₀, ExpInj.W₀, ExpInj.V₀_contDiff, ExpInj.W₀_contDiff,
    HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 11)
      (fun z hz => ExpInj.V₀_far (ExpInj.far_normSq hz)),
    HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 11) (fun z hz => ?_),
    ExpInj.phi₀, ExpInj.psi₀, ExpInj.phi₀_flow, ExpInj.psi₀_flow, ExpInj.same_time_one,
    ExpInj.differ⟩
  have h1 := ExpInj.far_normSq hz
  have h2 : 2 ≤ Complex.normSq (z - 3) := by
    by_contra h3
    have := ExpInj.near (not_le.mp h3).le
    linarith
  unfold ExpInj.W₀
  rw [ExpInj.K_far h2, ExpInj.V₀_far h1, map_zero]
